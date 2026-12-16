module
public import NeighborHistogram
public import QuadraticFibers

@[expose] public section
namespace ViramelisI.Quadratic

theorem toNat_sum_count (xs : List K) :
    (xs.map (fun x => (x != 0).toNat)).sum = xs.countP (· != 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases (x != 0) <;> simp [Bool.toNat, Nat.add_comm]

/-- Every length at least two has nonzero probability at least 2/3. -/
theorem nonzeroSumCount_ge (r : Nat) (hr : 2 ≤ r) :
    2 * 3^r ≤ 3 * nonzeroSumCount r := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j+2 := ⟨r-2, by omega⟩
  have h1 := nonzeroSumCount_succ j
  have h2 := nonzeroSumCount_succ (j+1)
  rw [show j+2 = j+1+1 by omega]
  simp only [Nat.pow_succ] at h1 h2 ⊢
  omega

private theorem no_self_neighbor {V : Type} [DecidableEq V] (v : V) (es : List (Edge V))
    (h : ∀ e ∈ es, e.1 ≠ e.2) : v ∉ neighbors v es := by
  induction es with
  | nil => simp [neighbors]
  | cons edge rest ih =>
    have hne := h edge (by simp)
    have ir := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    by_cases ha : edge.1 = v <;> by_cases hb : edge.2 = v
    · exact (hne (ha.trans hb.symm)).elim
    · exact (by simp [neighbors, ha, (Ne.symm hb : v ≠ edge.2), ir])
    · exact (by simp [neighbors, ha, hb, ir, (Ne.symm ha : v ≠ edge.1)])
    · exact (by simp [neighbors, ha, hb, ir])

private theorem vertexUpdate_zero_role {n : Nat} (k r : C) (u : Fin n → C) :
    vertexUpdate 0 (z k r) (fun w => z k (Fin.cases 0 u w)) =
       (fun w => z k (Fin.cases r u w)) := by
  funext w
  refine Fin.cases ?_ (fun _ => ?_) w <;> simp [vertexUpdate, Fin.succ_ne_zero]

theorem weighted_fiber_permutation (k : C) (f : K → Bool) :
    (f (z k 0)).toNat + (f (z k 1)).toNat + (f (z k 2)).toNat =
      nonzeroLabels.countP f := by
  have hk : ∀ j : C, j = 0 ∨ j = 1 ∨ j = 2 := by decide +kernel
  rcases hk k with rfl | rfl | rfl <;>
    simp only [show z 0 0 = 1 by decide, show z 0 1 = 2 by decide, show z 0 2 = 3 by decide,
      show z 1 0 = 2 by decide, show z 1 1 = 3 by decide, show z 1 2 = 1 by decide,
      show z 2 0 = 3 by decide, show z 2 1 = 1 by decide, show z 2 2 = 2 by decide,
      nonzeroLabels, List.countP_cons, List.countP_nil] <;>
    cases f 1 <;> cases f 2 <;> cases f 3 <;> decide

/-- Weight bound for an even positive-degree distinguished vertex, with distinct neighbors. -/
theorem graphNonzeroCount_even_vertex_histogram {n : Nat} (k : C) (g : Option C)
    (es : List (Edge (Fin (n+1))))
    (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hs : (neighbors 0 es).Nodup)
    (he : (neighbors 0 es).length % 2 = 0) :
    let r := (neighbors 0 es).length
    2 * (3^(n-r) * nonzeroSumCount r) ≤ graphNonzeroCount k g es := by
  let d := square (t k g)
  let vs := neighbors 0 es
  let w := tailVertices vs
  let r := w.length
  have hnot : 0 ∉ vs := no_self_neighbor 0 es hloop
  have hw : w.Nodup := tailVertices_nodup vs hs
  have hlen : vs.length = r := by simpa [r, w, hnot] using tailVertices_length vs hs
  let rhs (j : C) (u : Fin n → C) := (graphForm k g (Fin.cases j u) es != 0).toNat
  let ind (u : Fin n → C) := (labelTotal w u k != 0).toNat
  have hf (u : Fin n → C) : 2 * ind u ≤ rhs 0 u + rhs 1 u + rhs 2 u := by
    let l (w : Fin (n+1)) := z k (Fin.cases 0 u w)
    let p := vertexCoeffs 0 d l es
    have hhj (j : C) :
        rhs j u = (weightedGraph d (vertexUpdate 0 (z k j) l) es != 0).toNat := by
      simp only [rhs, graphForm_eq_weighted, l, vertexUpdate_zero_role, d]
    rw [hhj 0, hhj 1, hhj 2, weighted_fiber_permutation k (fun x => weightedGraph d (vertexUpdate 0 x l) es != 0), graph_fiber_count]
    have hq : p.quadratic = 0 := by
      have hh := vertexCoeffs_quadratic 0 d l es hloop
      rw [← neighbors_length 0 es, he] at hh
      simpa [p] using hh
    have hl : p.linear = labelTotal w u k := by
      have hh := vertexCoeffs_linear 0 d l es hloop
      change p.linear = labelTotal vs (Fin.cases 0 u) k at hh
      simpa [labelTotal_consRole vs hs, hnot, w, add_zero] using hh
    have hh : 2 * (p.linear != 0).toNat ≤ fiberCount p.quadratic p.linear p.constant := by
      rw [hq]
      by_cases hh : p.linear = 0
      · simp [hh]
      · have hb : (p.linear != 0) = true := by
          exact bne_iff_ne.mpr hh
        simpa [hb, Bool.toNat] using fiberCount_of_zero_quadratic p.linear p.constant hh
    simpa [ind, hl, p] using hh
  have hm := roleMass_le n _ _ hf
  rw [roleMass_mul, roleMass_add, roleMass_add] at hm
  change 2 * roleMass n ind ≤ graphNonzeroCount k g es at hm
  have hmass : roleMass n ind = 3^(n-r) * nonzeroSumCount r := by
    simpa [ind, r, nonzeroSumCount, toNat_sum_count] using
      roleMass_labelTotal n w hw k (fun x => (x != 0).toNat)
  rw [hmass] at hm
  change 2 * (3^(n-vs.length) * nonzeroSumCount vs.length) ≤ graphNonzeroCount k g es
  rw [hlen]
  exact hm

theorem nonzeroSumCount_pos (r : Nat) (hr : 0 < r) : 0 < nonzeroSumCount r := by
  by_cases h : r = 1
  · subst r
    decide +kernel
  · have hh := nonzeroSumCount_ge r (by omega)
    have hp : 0 < 3^r := Nat.pow_pos (by decide)
    omega

theorem nonzeroSumCount_strict (r : Nat) (hr : 3 ≤ r) :
    2 * 3^r < 3 * nonzeroSumCount r := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j+2 := ⟨r-2, by omega⟩
  have h1 := nonzeroSumCount_succ j
  have h2 := nonzeroSumCount_succ (j+1)
  have hj := nonzeroSumCount_pos j (by omega)
  rw [show j+2 = j+1+1 by omega]
  simp only [Nat.pow_succ] at h1 h2 ⊢
  omega

theorem graphNonzeroCount_even_vertex {n : Nat} (k : C) (g : Option C)
    (es : List (Edge (Fin (n+1))))
    (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hs : (neighbors 0 es).Nodup)
    (he : (neighbors 0 es).length % 2 = 0)
    (hd : 2 ≤ (neighbors 0 es).length) :
    4 * 3^(n+1) ≤ 9 * graphNonzeroCount k g es := by
  let r := (neighbors 0 es).length
  have hr : r ≤ n := by
    have hnot := no_self_neighbor (0 : Fin (n+1)) es hloop
    have hh := tailVertices_length (neighbors 0 es) hs
    have hw := distinct_length_le n _ (tailVertices_nodup (neighbors 0 es) hs)
    simp only [hnot, if_false, Nat.add_zero] at hh
    change (neighbors 0 es).length ≤ n
    rw [hh]
    exact hw
  have hm := graphNonzeroCount_even_vertex_histogram k g es hloop hs he
  change 2 * (3^(n-r) * nonzeroSumCount r) ≤ graphNonzeroCount k g es at hm
  have hmul := Nat.mul_le_mul_left (3^(n-r)) (nonzeroSumCount_ge r hd)
  rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 2, Nat.mul_assoc, ← Nat.pow_add,
    Nat.sub_add_cancel hr] at hmul
  rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 3, Nat.mul_assoc] at hmul
  rw [Nat.pow_succ]
  omega

theorem graphNonzeroCount_even_vertex_strict {n : Nat} (k : C) (g : Option C)
    (es : List (Edge (Fin (n+1))))
    (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hs : (neighbors 0 es).Nodup)
    (he : (neighbors 0 es).length % 2 = 0)
    (hd : 3 ≤ (neighbors 0 es).length) :
    4 * 3^(n+1) < 9 * graphNonzeroCount k g es := by
  let r := (neighbors 0 es).length
  have hr : r ≤ n := by
    have hnot := no_self_neighbor (0 : Fin (n+1)) es hloop
    have hh := tailVertices_length (neighbors 0 es) hs
    have hw := distinct_length_le n _ (tailVertices_nodup (neighbors 0 es) hs)
    simp only [hnot, if_false, Nat.add_zero] at hh
    change (neighbors 0 es).length ≤ n
    rw [hh]
    exact hw
  have hm := graphNonzeroCount_even_vertex_histogram k g es hloop hs he
  change 2 * (3^(n-r) * nonzeroSumCount r) ≤ graphNonzeroCount k g es at hm
  have hp : 0 < 3^(n-r) := Nat.pow_pos (by decide)
  have hmul := Nat.mul_lt_mul_of_pos_left (nonzeroSumCount_strict r hd) hp
  rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 2, Nat.mul_assoc, ← Nat.pow_add,
    Nat.sub_add_cancel hr] at hmul
  rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 3, Nat.mul_assoc] at hmul
  rw [Nat.pow_succ]
  omega

/-- The non-complemented 8/27 bound in the even-vertex branch. -/
theorem graphOnes_even_vertex {n : Nat} (k : C) (g : Option C) (eps : Bool)
    (es : List (Edge (Fin (n+1))))
    (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hs : (neighbors 0 es).Nodup)
    (he : (neighbors 0 es).length % 2 = 0)
    (hd : 2 ≤ (neighbors 0 es).length)
    (hb : constantTerm eps es.length = false) :
    8 * 3^(n+1) ≤ 27 * graphOnes k g eps es := by
  have hw := graphNonzeroCount_even_vertex k g es hloop hs he hd
  have hh := graphOnes_exact k g eps es
  rw [hb] at hh
  change 3 * graphOnes k g eps es = 2 * graphNonzeroCount k g es at hh
  simp only [Nat.pow_succ] at hw ⊢
  omega

theorem graphOnes_complemented {n : Nat} (k : C) (g : Option C) (eps : Bool)
    (es : List (Edge (Fin n))) (hb : constantTerm eps es.length = true) :
    3^n ≤ 3 * graphOnes k g eps es := by
  have hh := graphOnes_exact k g eps es
  rw [hb] at hh
  change 3 * graphOnes k g eps es + 2 * graphNonzeroCount k g es = 3 * 3^n at hh
  have hm := roleMass_le n (fun u => (graphForm k g u es != 0).toNat) (fun _ => 1)
    (fun u => by
      change (graphForm k g u es != 0).toNat ≤ 1
      generalize (graphForm k g u es != 0) = b
      cases b <;> decide)
  rw [roleMass_one] at hm
  change graphNonzeroCount k g es ≤ 3^n at hm
  omega

end ViramelisI.Quadratic
