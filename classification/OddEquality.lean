module
public import ResidualMixed

@[expose] public section
namespace ViramelisI.Quadratic

theorem degree_positive_mem {V : Type} [DecidableEq V] {es : List (Edge V)} {e : Edge V}
    (h : e ∈ es) :
    0 < (neighbors e.1 es).length ∧ 0 < (neighbors e.2 es).length := by
  constructor
  · rw [neighbors_length]
    by_cases hz : es.countP (meets e.1) = 0
    · exact ((List.countP_eq_zero.mp hz e h) (by simp [meets])).elim
    · omega
  · rw [neighbors_length]
    by_cases hz : es.countP (meets e.2) = 0
    · exact ((List.countP_eq_zero.mp hz e h) (by simp [meets])).elim
    · omega

theorem degree_add_avoiding {V : Type} [DecidableEq V] (v : V) (es : List (Edge V)) :
    (neighbors v es).length + es.countP (avoids v) = es.length := by
  rw [neighbors_length]
  induction es with
  | nil => rfl
  | cons e rest ih =>
    cases h : meets v e <;> simp [avoids, h] at * <;> omega

private theorem meets_both {V : Type} [DecidableEq V] (i j : V) (hij : i ≠ j) (e : Edge V)
    (hi : meets i e = true) (hj : meets j e = true) : between i j e = true := by
  simp only [meets, decide_eq_true_eq] at hi hj
  simp only [between, decide_eq_true_eq]
  rcases hi with h1 | h1 <;> rcases hj with h2 | h2
  · exact (hij (h1.symm.trans h2)).elim
  · exact Or.inl ⟨h1,h2⟩
  · exact Or.inr ⟨h2,h1⟩
  · exact (hij (h1.symm.trans h2)).elim

theorem degree_pair_le {V : Type} [DecidableEq V] (i j : V) (hij : i ≠ j)
    (es : List (Edge V)) :
    (neighbors i es).length + (neighbors j es).length ≤ es.length + edgeCount i j es := by
  rw [neighbors_length, neighbors_length]
  unfold edgeCount
  induction es with
  | nil => exact Nat.le_refl _
  | cons e rest ih =>
    simp only [List.countP_cons, List.length_cons]
    cases hi : meets i e <;> cases hj : meets j e
    · simp; omega
    · simp; omega
    · simp; omega
    · simp [meets_both i j hij e hi hj]; omega

def EdgesDisjoint {V : Type} (e f : Edge V) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

private theorem odd_residual_structure {n : Nat} (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hs : SimpleEdges es) (hn : es ≠ [])
    (hv : ∀ v, 0 < (neighbors v es).length → (neighbors v es).length % 2 = 1)
    (hd : square (t k g) ≠ 0) (he : 9 * graphNonzeroCount k g es = 4 * 3^n) :
    ∃ e f, es = [e,f] ∧ EdgesDisjoint e f := by
  have href (v : Fin n) (h : 0 < (neighbors v es).length) :
      (neighbors v es).length + 1 = es.length := by
    have hh := degree_add_avoiding v es
    rw [odd_vertex_deleting_one_edge_at_equality v k g es hs (hv v h) hd he] at hh
    exact hh
  obtain ⟨e,hm⟩ : ∃ e, e ∈ es := by
    cases es with
    | nil => contradiction
    | cons e _ => exact ⟨e,List.mem_cons_self⟩
  have ⟨hp,hq⟩ := degree_positive_mem hm
  have h1 := href e.1 hp
  have h2 := href e.2 hq
  have hb := degree_pair_le e.1 e.2 (hs.1 e hm) es
  have hc := hs.2 e.1 e.2 (hs.1 e hm)
  have ho := hv e.1 hp
  have hm2 : es.length = 2 := by omega
  have hd1 (v : Fin n) (h : 0 < (neighbors v es).length) : (neighbors v es).length = 1 := by
    have hh := href v h
    omega
  obtain ⟨e,f,h⟩ : ∃ e f, es = [e,f] := by
    cases es with
    | nil => contradiction
    | cons e rest =>
      cases rest with
      | nil => simp at hm2
      | cons f tail =>
        cases tail with
        | nil => exact ⟨e,f,rfl⟩
        | cons => simp at hm2
  refine ⟨e,f,h,?_⟩
  have hm : e ∈ es := by simp [h]
  have ⟨h1,h2⟩ := degree_positive_mem hm
  have hf (w : Fin n) (p : 0 < (neighbors w es).length) (he : meets w e = true) :
      meets w f = false := by
    have hh := hd1 w p
    rw [neighbors_length, h] at hh
    cases hf : meets w f <;> simp [he, hf] at hh ⊢
  have hA := hf e.1 h1 (by simp [meets])
  have hB := hf e.2 h2 (by simp [meets])
  simp only [meets, decide_eq_false_iff_not, not_or] at hA hB
  exact ⟨Ne.symm hA.1, Ne.symm hA.2, Ne.symm hB.1, Ne.symm hB.2⟩

private def twoEdgeLocal (k : C) (g : Option C) (eps : Bool) : Nat :=
  role3 fun w => role3 fun z => role3 fun y => role3 fun x =>
    (gauge k g eps x y ^^ gauge k g eps z w).toNat

private theorem twoEdgeLocal_lower (k : C) (g : Option C) (eps : Bool) :
    28 ≤ twoEdgeLocal k g eps := by
  cases g with
  | none => revert k eps; decide +kernel
  | some j => revert k eps j; decide +kernel

theorem disjoint_pair_bound {n : Nat} (k : C) (g : Option C) (eps : Bool)
    (e f : Edge (Fin n)) (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2) (hd : EdgesDisjoint e f) :
    28 * 3^n ≤ 81 * graphOnes k g eps [e,f] := by
  obtain ⟨i,j⟩ := e
  obtain ⟨p,q⟩ := f
  change i ≠ j at he
  change p ≠ q at hf
  obtain ⟨hip, hiq, hjp, hjq⟩ := hd
  change i ≠ p at hip
  change i ≠ q at hiq
  change j ≠ p at hjp
  change j ≠ q at hjq
  let F (u : Fin n → C) := (gauge k g eps (u i) (u j) ^^ gauge k g eps (u p) (u q)).toNat
  have hF : graphOnes k g eps [(i,j),(p,q)] = roleMass n F := by
    apply roleMass_congr
    intro u
    simp [F, graphSignal, Bool.xor_comm]
  let G (u : Fin n → C) := role3 fun y => role3 fun x => F (roleSet i x (roleSet j y u))
  have hG : roleMass n G = 9 * roleMass n F := roleMass_pair i j F
  have hH := roleMass_pair p q G
  have hlocal (u : Fin n → C) :
      (role3 fun w => role3 fun z => G (roleSet p z (roleSet q w u))) = twoEdgeLocal k g eps := by
    simp [G, role3, F, roleSet, twoEdgeLocal, Ne.symm he, Ne.symm hf,
      Ne.symm hip, Ne.symm hiq, Ne.symm hjp, Ne.symm hjq]
  change roleMass n (fun u => role3 fun w => role3 fun z => G (roleSet p z (roleSet q w u))) =
    9 * roleMass n G at hH
  rw [roleMass_congr n hlocal, hG, ← hF] at hH
  have hM := roleMass_mul n (twoEdgeLocal k g eps) (fun _ => 1)
  simp only [Nat.mul_one, roleMass_one] at hM
  rw [hM] at hH
  have hl := Nat.mul_le_mul_right (3^n) (twoEdgeLocal_lower k g eps)
  omega

private theorem gauge_square_nonzero_some (k j : C) : square (t k (some j)) ≠ 0 := by
  revert k j; decide +kernel

theorem positive_odd_excludes_equality {n : Nat} (k : C) (g : Option C) (eps : Bool)
    (es : List (Edge (Fin n))) (hs : SimpleEdges es) (hne : es ≠ [])
    (hv : ∀ v, 0 < (neighbors v es).length → (neighbors v es).length % 2 = 1) :
    27 * graphOnes k g eps es ≠ 8 * 3^n := by
  intro h
  have hb : constantTerm eps es.length = false := by
    cases hh : constantTerm eps es.length
    · rfl
    · have ht := graphOnes_complemented k g eps es hh
      have hp : 0 < 3^n := Nat.pow_pos (by decide)
      omega
  have ht := graphOnes_exact k g eps es
  rw [hb] at ht
  change 3 * graphOnes k g eps es = 2 * graphNonzeroCount k g es at ht
  have hQ : 9 * graphNonzeroCount k g es = 4 * 3^n := by omega
  cases g with
  | some j =>
    obtain ⟨e,f,hE,hD⟩ :=
      odd_residual_structure k (some j) es hs hne hv (gauge_square_nonzero_some k j) hQ
    have he : e.1 ≠ e.2 := hs.1 e (by simp [hE])
    have hf : f.1 ≠ f.2 := hs.1 f (by simp [hE])
    have hw := disjoint_pair_bound k (some j) eps e f he hf hD
    rw [hE] at h
    have hn : 0 < 3^n := Nat.pow_pos (by decide)
    omega
  | none =>
    obtain ⟨e,hm⟩ : ∃ e, e ∈ es := by
      cases es with
      | nil => contradiction
      | cons e _ => exact ⟨e,List.mem_cons_self⟩
    let r := (neighbors e.1 es).length
    have hp : 0 < r := (degree_positive_mem hm).1
    have hh : r%2 = 1 := hv e.1 hp
    have hS := simple_neighbor_nodup es hs e.1
    have hr : r ≤ n := distinct_length_le n _ hS
    have hp' : 0 < (3 : Nat)^(n-r) := Nat.pow_pos (by decide)
    have hz := zero_gauge_histogram e.1 k es hs.1 hS
    change 2 * (3^(n-r) * nonzeroSumCount r) ≤ 3 * graphNonzeroCount k none es at hz
    have hstar := Nat.mul_lt_mul_of_pos_left
      (nonzeroSumCount_above_second r hp (by omega) (by omega)) hp'
    rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 20, Nat.mul_assoc, ← Nat.pow_add,
      Nat.sub_add_cancel hr] at hstar
    rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 27, Nat.mul_assoc] at hstar
    have hpos : 0 < 3^n := Nat.pow_pos (by decide)
    omega

/-- Complete graph-equality classification for every table represented in the gauge family. -/
theorem graph_equality_iff {n : Nat} (k : C) (g : Option C) (eps : Bool)
    (es : List (Edge (Fin n))) (hs : SimpleEdges es) (hne : es ≠ []) :
    27 * graphOnes k g eps es = 8 * 3^n ↔ IsC4OrGaugedP3 k g es := by
  constructor
  · intro h
    by_cases hp : ∃ v, 2 ≤ (neighbors v es).length ∧ (neighbors v es).length % 2 = 0
    · obtain ⟨v,h0,h1⟩ := hp
      exact even_equality_shape v k g eps es hs h1 h0 h
    · have hv (v : Fin n) (ht : 0 < (neighbors v es).length) : (neighbors v es).length % 2 = 1 := by
        by_cases h0 : (neighbors v es).length % 2 = 0
        · exact (hp ⟨v,by omega,h0⟩).elim
        · omega
      exact (positive_odd_excludes_equality k g eps es hs hne hv h).elim
  · exact equality_from_shape k g eps es hs

end ViramelisI.Quadratic
