module
public import DegreeTwoSecond

@[expose] public section
namespace ViramelisI.Quadratic

section
variable {V : Type} [DecidableEq V]

def pulse (v : V) (a : K) (w : V) : K := if w = v then a else 0
def plusLabels (x y : V → K) : V → K := fun v => add (x v) (y v)
def cross (es : List (Edge V)) (x y : V → K) : K :=
  foldField es (fun e => add (mul (x e.1) (y e.2)) (mul (y e.1) (x e.2)))

private theorem wzero (a b : K) : edgeWeight 0 a b = mul a b := by
  revert a b; decide +kernel

omit [DecidableEq V] in
theorem squareFree_fold (es : List (Edge V)) (x : V → K) :
    weightedGraph 0 x es = foldField es (fun e => mul (x e.1) (x e.2)) := by
  simp only [weightedGraph_fold, wzero]

omit [DecidableEq V] in
theorem squareFree_add (es : List (Edge V)) (x y : V → K) :
    weightedGraph 0 (plusLabels x y) es =
      add (weightedGraph 0 x es) (add (weightedGraph 0 y es) (cross es x y)) := by
  simp only [squareFree_fold, plusLabels, cross, ← foldField_add]
  congr 1
  funext e
  have hh (a b c d : K) : mul (add a b) (add c d) =
      add (mul a c) (add (mul b d) (add (mul a d) (mul b c))) := by
    revert a b c d; decide +kernel
  exact hh _ _ _ _

omit [DecidableEq V] in
theorem cross_add_right (es : List (Edge V)) (x y z : V → K) :
    cross es x (plusLabels y z) = add (cross es x y) (cross es x z) := by
  simp only [cross, plusLabels, ← foldField_add]
  congr 1
  funext e
  rw [mul_add, add_mul, field_add_interchange]

omit [DecidableEq V] in
theorem cross_add_left (es : List (Edge V)) (x y z : V → K) :
    cross es (plusLabels x y) z = add (cross es x z) (cross es y z) := by
  simp only [cross, plusLabels, ← foldField_add]
  congr 1
  funext e
  rw [add_mul, mul_add, field_add_interchange]

omit [DecidableEq V] in
theorem squareFree_one (es : List (Edge V)) :
    weightedGraph 0 (fun _ => 1) es = parityScalar 1 es.length := by
  rw [squareFree_fold]
  have h : (fun _ : Edge V => mul 1 1) = fun _ => if true then 1 else 0 := by
    funext a; decide
  rw [h, foldField_parity]
  have hn : es.countP (fun _ => true) = es.length := List.countP_eq_length.mpr (by simp)
  rw [hn]

theorem pulse_zero_graph (es : List (Edge V)) (v : V) (a : K)
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) : weightedGraph 0 (pulse v a) es = 0 := by
  rw [squareFree_fold]
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have hh := hloop e (by simp)
    have hrest := ih (fun e he => hloop e (List.mem_cons_of_mem _ he))
    have hz : ∀ c : K, mul c 0 = 0 ∧ mul 0 c = 0 := by decide +kernel
    change add (foldField rest _) (mul (pulse v a e.1) (pulse v a e.2)) = 0
    rw [hrest, zero_add]
    by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v
    · exact (hh (h1.trans h2.symm)).elim
    · simpa [pulse, h1, h2] using (hz a).1
    · simpa [pulse, h1, h2] using (hz a).2
    · simpa [pulse, h1, h2] using (hz 0).1

theorem cross_one_pulse (es : List (Edge V)) (v : V) (a : K)
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) :
    cross es (fun _ => 1) (pulse v a) = parityScalar a (neighbors v es).length := by
  rw [neighbors_length, ← foldField_parity]
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have hrest := ih (fun e he => hloop e (List.mem_cons_of_mem _ he))
    have hn := hloop e (by simp)
    have he : add (mul 1 (pulse v a e.2)) (mul (pulse v a e.1) 1) =
        if meets v e then a else 0 := by
      have hh : ∀ a : K, mul a 1 = a ∧ mul 1 a = a := by decide +kernel
      by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v
      · exact (hn (h1.trans h2.symm)).elim
      · simp [pulse, meets, h1, h2, (hh _).1, (hh _).2, zero_add]
      · simp [pulse, meets, h1, h2, (hh _).1, (hh _).2, add_zero]
      · simp [pulse, meets, h1, h2, (hh _).1, (hh _).2, add_zero]
    change add (cross rest (fun _ => 1) (pulse v a)) _ = add (foldField rest _) _
    rw [hrest]
    exact congrArg (fun x => add _ x) he

private theorem pulse_cross_local (a b : K) (p q r s : Bool)
    (hpq : (p && q) = false) (hrs : (r && s) = false) :
    add (mul (if p then a else 0) (if s then b else 0))
        (mul (if q then b else 0) (if r then a else 0)) =
      if p && s || q && r then mul a b else 0 := by
  revert a b p q r s; decide +kernel

theorem cross_pulse_pulse (es : List (Edge V)) (i j : V) (hij : i ≠ j) (a b : K) :
    cross es (pulse i a) (pulse j b) = parityScalar (mul a b) (edgeCount i j es) := by
  rw [edgeCount, ← foldField_parity]
  unfold cross
  congr 1
  funext e
  have hh (v : V) : (decide (v = i) && decide (v = j)) = false := by
    by_cases hv : v = i
    · subst v; simp [hij]
    · simp [hv]
  simpa [pulse, between, Bool.decide_or, Bool.decide_and] using
    pulse_cross_local a b (decide (e.1 = i)) (decide (e.1 = j)) (decide (e.2 = i))
      (decide (e.2 = j)) (hh e.1) (hh e.2)

private theorem label_pulse {n : Nat} (l : List (Fin n)) (v : Fin n) (a : K) :
    neighborLinear l (pulse v a) = parityScalar a (l.count v) := by
  change foldField l (pulse v a) = _
  rw [List.count_eq_countP, ← foldField_parity]
  congr 1
  funext w
  simp [pulse, beq_iff_eq]

theorem neighborLinear_one {n : Nat} (l : List (Fin n)) :
    neighborLinear l (fun _ => 1) = parityScalar 1 l.length := by
  change foldField l (fun _ => 1) = _
  have hh : (fun _ : Fin n => (1 : K)) = fun _ => if true then 1 else 0 := rfl
  rw [hh, foldField_parity]
  have hl : l.countP (fun _ => true) = l.length := List.countP_eq_length.mpr (by simp)
  rw [hl]

theorem neighborLinear_pulse {n : Nat} (es : List (Edge (Fin n))) (v i : Fin n) (a : K)
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) :
    neighborLinear (neighbors v es) (pulse i a) = parityScalar a (edgeCount v i es) := by
  rw [label_pulse, neighbor_count v i es hloop]

theorem edgeCount_eq_one_of_neighbor {n : Nat} (es : List (Edge (Fin n))) (v i : Fin n)
    (hs : SimpleEdges es) (hm : i ∈ neighbors v es) : edgeCount v i es = 1 := by
  have hi : v ≠ i := by
    intro he
    subst i
    have hz := neighbor_count v v es hs.1
    rw [loopless_self_count v es hs.1] at hz
    exact (List.count_eq_zero.mp hz) hm
  have hh := hs.2 v i hi
  have hp : edgeCount v i es ≠ 0 := by
    rw [← neighbor_count v i es hs.1]
    exact fun h => (List.count_eq_zero.mp h) hm
  omega

end
end ViramelisI.Quadratic
