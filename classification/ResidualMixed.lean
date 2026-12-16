module
public import GraphResidual

@[expose] public section
namespace ViramelisI.Quadratic

def mixedProbe {V : Type} [DecidableEq V] (f : (V → K) → K) (i j : V) : K :=
  add (f (onPair i j)) (add (f (onOne i)) (f (onOne j)))

theorem onPair_as_add {V : Type} [DecidableEq V] (i j : V) (h : i ≠ j) :
    onPair i j = fun u => add (onOne i u) (onOne j u) := by
  funext u
  by_cases hu : u = i
  · simp [onPair, onOne, hu, h, add_zero]
  · by_cases hw : u = j
    · simp [onPair, onOne, hw, Ne.symm h, zero_add]
    · simp [onPair, onOne, hu, hw, zero_add]

theorem neighborLinear_add {n : Nat} (l : List (Fin n)) (x y : Fin n → K) :
    neighborLinear l (fun v => add (x v) (y v)) =
      add (neighborLinear l x) (neighborLinear l y) :=
  foldField_add l x y

private theorem scale_square_add (c a b : K) :
    mul c (square (add a b)) = add (mul c (square a)) (mul c (square b)) := by
  revert a b c; decide +kernel

theorem mixedProbe_add {V : Type} [DecidableEq V] (f g : (V → K) → K) (i j : V) :
    mixedProbe (fun u => add (f u) (g u)) i j = add (mixedProbe f i j) (mixedProbe g i j) := by
  simp only [mixedProbe]
  rw [field_add_interchange (f (onOne i)) (g (onOne i)) (f (onOne j)) (g (onOne j)),
      field_add_interchange]

theorem mixedProbe_neighbor_square {n : Nat} (l : List (Fin n)) (c : K) (i j : Fin n) (h : i ≠ j) :
    mixedProbe (fun u => mul c (square (neighborLinear l u))) i j = 0 := by
  simp only [mixedProbe]
  rw [onPair_as_add i j h, neighborLinear_add, scale_square_add, add_self]

private theorem update_onOne_same {V : Type} [DecidableEq V] (v : V) :
    vertexUpdate v 0 (onOne v) = fun _ => 0 := by
  funext u
  by_cases h : u = v <;> simp [onOne, vertexUpdate, h]

private theorem update_onOne_other {V : Type} [DecidableEq V] (v i : V) (hi : i ≠ v) :
    vertexUpdate v 0 (onOne i) = onOne i := by
  funext u
  by_cases h : u = v <;> simp [onOne, vertexUpdate, h, Ne.symm hi]

private theorem update_onPair_other {V : Type} [DecidableEq V] (v i j : V) (hi : i ≠ v) (hj : j ≠ v) :
    vertexUpdate v 0 (onPair i j) = onPair i j := by
  funext u
  by_cases h : u = v <;> simp [onPair, vertexUpdate, h, Ne.symm hi, Ne.symm hj]

private theorem update_onPair_left {V : Type} [DecidableEq V] (v j : V) (h : v ≠ j) :
    vertexUpdate v 0 (onPair v j) = onOne j := by
  funext u
  by_cases hu : u = v <;> simp [onPair, onOne, vertexUpdate, hu, h]

private theorem update_onPair_right {V : Type} [DecidableEq V] (v i : V) (h : i ≠ v) :
    vertexUpdate v 0 (onPair i v) = onOne i := by
  funext u
  by_cases hu : u = v <;> simp [onPair, onOne, vertexUpdate, hu, Ne.symm h]

private theorem weightedGraph_zero {V : Type} (d : K) (es : List (Edge V)) :
    weightedGraph d (fun _ => 0) es = 0 := by
  have he : ∀ d : K, edgeWeight d 0 0 = 0 := by decide +kernel
  induction es with
  | nil => rfl
  | cons e rest ih =>
    change add (weightedGraph d (fun _ => 0) rest) (edgeWeight d 0 0) = 0
    rw [ih, he, zero_add]

theorem graphResidual_mixed {n : Nat} (v i j : Fin n) (d a : K)
    (es : List (Edge (Fin n))) (h : i ≠ j) :
    mixedProbe (graphResidual v d a es).eval i j =
      if i ≠ v ∧ j ≠ v then parityScalar 1 (edgeCount i j es) else 0 := by
  have hf : (graphResidual v d a es).eval = fun u =>
       add (weightedGraph d (vertexUpdate v 0 u) es)
           (mul (inv a) (square (neighborLinear (neighbors v es) u))) :=
    funext (graphResidual_eval v d a es)
  rw [hf, mixedProbe_add, mixedProbe_neighbor_square _ _ _ _ h, add_zero]
  by_cases hi : i = v
  · subst i
    simp only [mixedProbe]
    rw [update_onPair_left v j h, update_onOne_same, update_onOne_other v j (Ne.symm h),
        weightedGraph_zero, zero_add, add_self]
    simp
  · by_cases hj : j = v
    · subst j
      simp only [mixedProbe]
      rw [update_onPair_right v i h, update_onOne_same, update_onOne_other v i h,
          weightedGraph_zero, add_zero, add_self]
      simp
    · change add (weightedGraph d (vertexUpdate v 0 (onPair i j)) es)
          (add (weightedGraph d (vertexUpdate v 0 (onOne i)) es)
               (weightedGraph d (vertexUpdate v 0 (onOne j)) es)) = _
      rw [update_onPair_other v i j hi hj, update_onOne_other v i hi, update_onOne_other v j hj,
          mixed_coefficient d i j h es]
      simp [hi, hj, edgeCount]

private theorem canonicalSpecial_mixed (a b : K) :
    add (specialTwoTerm a b 1 1)
      (add (specialTwoTerm a b 1 0) (specialTwoTerm a b 0 1)) = b := by
  revert a b; decide +kernel

theorem specialTwoTerm_mixed {n : Nat} (i j : Fin n) (a b : K) (h : i ≠ j) :
    mixedProbe (fun x : Fin n → K => specialTwoTerm a b (x i) (x j)) i j = b := by
  simpa [mixedProbe, onPair, onOne, h, Ne.symm h] using canonicalSpecial_mixed a b

private theorem specialTwoTerm_mixed_off {n : Nat} (i j v w : Fin n) (a b : K)
    (hw : v ≠ w) (hpair : ¬((v = i ∧ w = j) ∨ (v = j ∧ w = i))) :
    mixedProbe (fun x : Fin n → K => specialTwoTerm a b (x i) (x j)) v w = 0 := by
  have hdis (u : Fin n) : onOne v u = 0 ∨ onOne w u = 0 := by
    by_cases h : u = v
    · exact Or.inr (by simp [onOne, h, hw])
    · exact Or.inl (by simp [onOne, h])
  have hh1 : onOne v i = 0 ∨ onOne w j = 0 := by
    by_cases hi : i = v
    · have hj : j ≠ w := fun hj => hpair (Or.inl ⟨hi.symm,hj.symm⟩)
      exact Or.inr (by simp [onOne, hj])
    · exact Or.inl (by simp [onOne, hi])
  have hh2 : onOne w i = 0 ∨ onOne v j = 0 := by
    by_cases hi : i = w
    · have hj : j ≠ v := fun hj => hpair (Or.inr ⟨hj.symm,hi.symm⟩)
      exact Or.inr (by simp [onOne, hj])
    · exact Or.inl (by simp [onOne, hi])
  simp only [mixedProbe]
  rw [onPair_as_add v w hw]
  exact specialTwoTerm_probe a b _ _ _ _ (hdis i) (hdis j) hh1 hh2

def avoids {V : Type} [DecidableEq V] (v : V) (e : Edge V) : Bool := !meets v e

theorem graphResidual_single_survivor {n : Nat} (v : Fin n) (d a : K)
    (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (h : 3 * (graphResidual v d a es).mass = 3^n) :
    (es.countP (avoids v)) = 1 := by
  obtain ⟨i,j,hij,x,y,hx,hy,he⟩ := HQuad.mass_one_third_shape _ h
  have hf : (graphResidual v d a es).eval = fun u => specialTwoTerm x y (u i) (u j) := funext he
  have hz (p q : Fin n) (hpq : p ≠ q) :
      mixedProbe (fun u => specialTwoTerm x y (u i) (u j)) p q =
        if p ≠ v ∧ q ≠ v then parityScalar 1 (edgeCount p q es) else 0 := by
    rw [← hf]
    exact graphResidual_mixed v p q d a es hpq
  have hy' := hz i j hij
  rw [specialTwoTerm_mixed i j x y hij] at hy'
  have hiv : i ≠ v ∧ j ≠ v := by
    by_cases h : i ≠ v ∧ j ≠ v
    · exact h
    · simp [h] at hy'
      contradiction
  rw [if_pos hiv] at hy'
  have hc : edgeCount i j es = 1 := by
    have hh := hs.2 i j hij
    by_cases h : edgeCount i j es = 0
    · simp [h, parityScalar] at hy'
      contradiction
    · omega
  have hp (e : Edge (Fin n)) (hm : e ∈ es) :
      avoids v e = true ↔ between i j e = true := by
    simp only [avoids, Bool.not_eq_true', meets, between, decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · intro he'
      have hi' : e.1 ≠ v := fun hv => he' (Or.inl hv)
      have hj' : e.2 ≠ v := fun hv => he' (Or.inr hv)
      by_cases hh : (e.1 = i ∧ e.2 = j) ∨ (e.1 = j ∧ e.2 = i)
      · exact hh
      · have hb := hz e.1 e.2 (hs.1 e hm)
        rw [specialTwoTerm_mixed_off i j e.1 e.2 x y (hs.1 e hm) hh,
          if_pos ⟨hi',hj'⟩] at hb
        have h1 := edgeCount_pos_mem hm
        have h2 := hs.2 e.1 e.2 (hs.1 e hm)
        have h3 : edgeCount e.1 e.2 es = 1 := by omega
        simp [h3, parityScalar] at hb
    · intro he'
      rcases he' with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · rw [hi,hj]
        exact fun h => h.elim hiv.1 hiv.2
      · rw [hi,hj]
        exact fun h => h.elim hiv.2 hiv.1
  rwa [List.countP_congr hp]

theorem odd_vertex_deleting_one_edge_at_equality {n : Nat} (v : Fin n) (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (hodd : (neighbors v es).length % 2 = 1) (hd : square (t k g) ≠ 0)
    (he : 9 * graphNonzeroCount k g es = 4 * 3^n) :
    es.countP (avoids v) = 1 :=
  graphResidual_single_survivor v _ _ es hs (graphResidual_one_third_of_equality v k g es hs hodd hd he)

end ViramelisI.Quadratic
