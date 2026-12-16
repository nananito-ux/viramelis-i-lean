module
public import MergeRigidity

@[expose] public section
namespace ViramelisI.Quadratic

section
variable {V : Type} [DecidableEq V]

theorem center_neighbor_exclusions (i j : V) (es : List (Edge V)) (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (ht : IsTwoCenter i j es) :
    i ∉ neighbors i es ∧ j ∉ neighbors i es := by
  constructor
  · apply List.count_eq_zero.mp
    rw [neighbor_count i i es hloop, loopless_self_count i es hloop]
  · apply List.count_eq_zero.mp
    rw [neighbor_count i j es hloop, ht.1]

theorem center_neighbors_perm (i j : V) (es : List (Edge V))
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) (ht : IsTwoCenter i j es) :
    (neighbors i es).Perm (neighbors j es) := by
  apply List.perm_iff_count.mpr
  intro a
  rw [neighbor_count i a es hloop, neighbor_count j a es hloop]
  by_cases hai : a = i
  · subst a
    rw [loopless_self_count i es hloop, edgeCount_symm j i, ht.1]
  · by_cases haj : a = j
    · subst a
      rw [loopless_self_count j es hloop, ht.1]
    · exact ht.2.2 a hai haj

theorem foldField_perm {W : Type} (f : W → K) {a b : List W} (h : a.Perm b) :
    foldField a f = foldField b f := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    exact congrArg (fun s => add s (f a)) ih
  | swap a b l =>
    change add (add (foldField l f) (f a)) (f b) = add (add (foldField l f) (f b)) (f a)
    rw [add_assoc, add_assoc, add_comm (f a)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem edge_swap (d a b : K) : edgeWeight d a b = edgeWeight d b a := by
  revert d a b; decide +kernel

private theorem edge_pair_factor (d a b x : K) :
    add (edgeWeight d a x) (edgeWeight d b x) =
      add (mul (add a b) x) (mul d (square (add a b))) := by
  revert d a b x; decide +kernel

theorem star_fold (d : K) (i j : V) (u : V → K) (es : List (Edge V))
    (hij : i ≠ j)
    (he : ∀ e ∈ es, ((e.1 = i ∨ e.1 = j) ∧ e.2 ≠ i ∧ e.2 ≠ j) ∨
                     ((e.2 = i ∨ e.2 = j) ∧ e.1 ≠ i ∧ e.1 ≠ j)) :
    weightedGraph d u es =
      add (foldField (neighbors i es) (fun x => edgeWeight d (u i) (u x)))
          (foldField (neighbors j es) (fun x => edgeWeight d (u j) (u x))) := by
  induction es with
  | nil => exact (zero_add 0).symm
  | cons e rest ih =>
    have hr := ih (fun x hx => he x (List.mem_cons_of_mem _ hx))
    rw [show weightedGraph d u (e :: rest) =
      add (weightedGraph d u rest) (edgeWeight d (u e.1) (u e.2)) by rfl, hr]
    obtain (⟨ei | ej, ni, nj⟩ | ⟨ei | ej, ni, nj⟩) := he e (by simp)
    · simp only [neighbors, ei, hij, ni, nj, if_true, if_false]
      change add (add _ _) (edgeWeight d (u i) (u e.2)) = add (add _ (edgeWeight d (u i) (u e.2))) _
      rw [add_assoc, add_assoc, add_comm (edgeWeight d (u i) (u e.2))]
      rfl
    · simp only [neighbors, ej, Ne.symm hij, ni, nj, if_true, if_false]
      exact add_assoc _ _ _
    · simp only [neighbors, ei, hij, ni, nj, if_true, if_false]
      rw [edge_swap d (u e.1)]
      change add (add _ _) (edgeWeight d (u i) (u e.1)) = add (add _ (edgeWeight d (u i) (u e.1))) _
      rw [add_assoc, add_assoc, add_comm (edgeWeight d (u i) (u e.1))]
      rfl
    · simp only [neighbors, ej, Ne.symm hij, ni, nj, if_true, if_false]
      rw [edge_swap d (u e.1)]
      exact add_assoc _ _ _

private theorem edgeCount_pos_of_mem {es : List (Edge V)} {e : Edge V} (he : e ∈ es) :
    0 < edgeCount e.1 e.2 es := by
  have hh : edgeCount e.1 e.2 es ≠ 0 := by
    intro h
    exact (List.countP_eq_zero.mp h e he) (by simp [between])
  omega

theorem twoCenter_edges (i j : V) (es : List (Edge V))
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) (ht : IsTwoCenter i j es) :
    ∀ e ∈ es, ((e.1 = i ∨ e.1 = j) ∧ e.2 ≠ i ∧ e.2 ≠ j) ∨
              ((e.2 = i ∨ e.2 = j) ∧ e.1 ≠ i ∧ e.1 ≠ j) := by
  intro e he
  have hh := edgeCount_pos_of_mem he
  have hn := hloop e he
  by_cases h1 : e.1 = i ∨ e.1 = j
  · rcases Classical.em (e.2 = i ∨ e.2 = j) with hh' | hh'
    · rcases h1 with hi | hj <;> rcases hh' with hi' | hj'
      · exact (hn (hi.trans hi'.symm)).elim
      · rw [hi, hj', ht.1] at hh
        omega
      · rw [hj, hi', edgeCount_symm j i, ht.1] at hh
        omega
      · exact (hn (hj.trans hj'.symm)).elim
    · exact Or.inl ⟨h1, fun h => hh' (Or.inl h), fun h => hh' (Or.inr h)⟩
  · by_cases h2 : e.2 = i ∨ e.2 = j
    · exact Or.inr ⟨h2, fun h => h1 (Or.inl h), fun h => h1 (Or.inr h)⟩
    · have hz := ht.2.1 e.1 e.2 hn (fun h => h1 (Or.inl h)) (fun h => h1 (Or.inr h))
        (fun h => h2 (Or.inl h)) (fun h => h2 (Or.inr h))
      omega

omit [DecidableEq V] in
private theorem fold_const (l : List V) (a : K) :
    foldField l (fun _ => a) = parityScalar a l.length := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    change add (foldField rest (fun _ => a)) a = parityScalar a (rest.length+1)
    rw [ih, parityScalar_succ]

omit [DecidableEq V] in
private theorem fold_mul (l : List V) (f : V → K) (a : K) :
    foldField l (fun x => mul a (f x)) = mul a (foldField l f) := by
  induction l with
  | nil =>
    change 0 = mul a 0
    revert a; decide +kernel
  | cons x rest ih =>
    change add (foldField rest (fun x => mul a (f x))) (mul a (f x)) =
      mul a (add (foldField rest f) (f x))
    rw [ih, mul_add]

private theorem mul_square_distrib (d a : K) : mul d (square a) = mul a (mul d a) := by
  revert d a; decide +kernel

/-- Two-center exact factorization; the gauge coefficient sees the parity of the number of leaves. -/
theorem twoCenter_factor (d : K) (i j : V) (u : V → K) (es : List (Edge V))
    (hij : i ≠ j) (hloop : ∀ e ∈ es, e.1 ≠ e.2) (ht : IsTwoCenter i j es) :
    let l := neighbors i es
    let a := add (u i) (u j)
    weightedGraph d u es = mul a (add (foldField l u) (mul (parityScalar d l.length) a)) := by
  have he := twoCenter_edges i j es hloop ht
  rw [star_fold d i j u es hij he]
  rw [← foldField_perm (fun x => edgeWeight d (u j) (u x)) (center_neighbors_perm i j es hloop ht),
      ← foldField_add]
  simp only [edge_pair_factor, foldField_add, fold_mul, fold_const]
  rw [mul_add]
  by_cases h : (neighbors i es).length % 2 = 1
  · simp only [parityScalar, h, if_true, mul_square_distrib]
  · have hz (d a : K) : mul d 0 = mul a (mul 0 a) := by revert d a; decide +kernel
    simp only [parityScalar, h, if_false]
    rw [hz d (add (u i) (u j))]

end
end ViramelisI.Quadratic
