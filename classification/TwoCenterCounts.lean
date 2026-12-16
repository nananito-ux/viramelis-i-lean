module
public import TwoCenterWeight
public import OriginalDegreeRestriction

@[expose] public section
namespace ViramelisI.Quadratic

def role3 (f : C → Nat) : Nat := f 0 + f 1 + f 2

theorem roleMass_pair {n : Nat} (i j : Fin n) (f : (Fin n → C) → Nat) :
    roleMass n (fun u => role3 fun y => role3 fun x => f (roleSet i x (roleSet j y u))) =
      9 * roleMass n f := by
  let g (u : Fin n → C) := role3 fun x => f (roleSet i x u)
  have hi : roleMass n g = 3 * roleMass n f := roleMass_coordinate i f
  have hj : roleMass n (fun u => role3 fun y => g (roleSet j y u)) = 3 * roleMass n g :=
    roleMass_coordinate j g
  change roleMass n (fun u => role3 fun y => g (roleSet j y u)) = _
  rw [hj, hi]
  omega

private theorem roleSet_keep {n : Nat} (j : Fin n) (r : C) (u : Fin n → C)
    (l : List (Fin n)) (hj : j ∉ l) (k : C) :
    labelTotal l (roleSet j r u) k = labelTotal l u k := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have ha : a ≠ j := fun h => hj (by simp [h])
    have hr : j ∉ rest := fun h => hj (List.mem_cons_of_mem _ h)
    change add (labelTotal rest (roleSet j r u) k) (z k (roleSet j r u a)) =
      add (labelTotal rest u k) (z k (u a))
    rw [ih hr]
    simp [roleSet, ha]

def centerLocal (k : C) (p l : K) (x y : C) : Nat :=
  let a := add (z k x) (z k y)
  (mul a (add l (mul p a)) != 0).toNat

theorem centerLocal_count_noGauge (k : C) (l : K) :
    (role3 fun y => role3 fun x => centerLocal k 0 l x y) = 6 * (l != 0).toNat := by
  revert k l; decide +kernel

theorem centerLocal_count_gauge (k : C) (p l : K) (hp : p ≠ 0) :
    (role3 fun y => role3 fun x => centerLocal k p l x y) + 2 * (l != 0).toNat = 6 := by
  revert k p l; decide +kernel

theorem twoCenter_local_score {n : Nat} (i j : Fin n) (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hij : i ≠ j) (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (ht : IsTwoCenter i j es) (u : Fin n → C) (x y : C) :
    let l := neighbors i es
    graphLabelScore k g es (roleSet i x (roleSet j y u)) =
      centerLocal k (parityScalar (square (t k g)) l.length) (labelTotal l u k) x y := by
  have hc := center_neighbor_exclusions i j es hloop ht
  simp only [graphLabelScore, graphForm_eq_weighted, twoCenter_factor _ _ _ _ _ hij hloop ht]
  change centerLocal k _ (labelTotal (neighbors i es) (roleSet i x (roleSet j y u)) k)
    (roleSet i x (roleSet j y u) i) (roleSet i x (roleSet j y u) j) = _
  rw [roleSet_keep i x _ _ hc.1, roleSet_keep j y _ _ hc.2]
  simp [roleSet, Ne.symm hij]

theorem twoCenter_sample_counts {n : Nat} (i j : Fin n) (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hij : i ≠ j) (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (ht : IsTwoCenter i j es) (hs : (neighbors i es).Nodup) :
    let r := (neighbors i es).length
    let m := 3^(n-r) * nonzeroSumCount r
    if parityScalar (square (t k g)) r = 0 then
      9 * graphNonzeroCount k g es = 6 * m
    else 9 * graphNonzeroCount k g es + 2 * m = 6 * 3^n := by
  let r := (neighbors i es).length
  let p := parityScalar (square (t k g)) r
  let score (u : Fin n → C) := role3 fun y => role3 fun x => graphLabelScore k g es (roleSet i x (roleSet j y u))
  let s (u : Fin n → C) := (labelTotal (neighbors i es) u k != 0).toNat
  have hg : roleMass n score = 9 * graphNonzeroCount k g es := roleMass_pair i j _
  have hs' : roleMass n s = 3^(n-r) * nonzeroSumCount r := mass_neighbor_nonzero i k es hs
  have hscore (u : Fin n → C) : score u =
      role3 fun y => role3 fun x => centerLocal k p (labelTotal (neighbors i es) u k) x y := by
    unfold score
    simp only [twoCenter_local_score i j k g es hij hloop ht, p, r]
  change if p = 0 then 9 * graphNonzeroCount k g es = 6 * _ else _
  by_cases hp : p = 0
  · have hh (u : Fin n → C) : score u = 6 * s u := by
      rw [hscore, hp, centerLocal_count_noGauge]
    have hm := roleMass_congr n hh
    rw [roleMass_mul, hg, hs'] at hm
    simpa [hp] using hm
  · have hh (u : Fin n → C) : score u + 2 * s u = 6 := by
      rw [hscore]
      exact centerLocal_count_gauge _ _ _ hp
    have hm := roleMass_congr n hh
    rw [roleMass_add, roleMass_mul, hg, hs'] at hm
    have h6 : roleMass n (fun _ => 6) = 6 * 3^n := by
      have hh := roleMass_mul n 6 (fun _ => 1)
      simpa only [Nat.mul_one, roleMass_one] using hh
    rw [h6] at hm
    simpa [hp] using hm

/-- Among nonempty two-center graphs, weight 4/9 forces either a two-leaf graph,
    or one leaf with nonzero gauge. -/
theorem twoCenter_equality_leaves {n : Nat} (i j : Fin n) (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hij : i ≠ j) (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (ht : IsTwoCenter i j es) (hs : (neighbors i es).Nodup)
    (hpos : 0 < (neighbors i es).length) (heq : 4 * 3^n = 9 * graphNonzeroCount k g es) :
    (neighbors i es).length = 2 ∨ ((neighbors i es).length = 1 ∧ square (t k g) ≠ 0) := by
  let r := (neighbors i es).length
  have hr : r ≤ n := distinct_length_le n _ hs
  have hpos' : 0 < r := hpos
  let p := parityScalar (square (t k g)) r
  have h := twoCenter_sample_counts i j k g es hij hloop ht hs
  change (if p = 0 then 9 * graphNonzeroCount k g es = 6 * (3^(n-r) * nonzeroSumCount r)
          else 9 * graphNonzeroCount k g es + 2 * (3^(n-r) * nonzeroSumCount r) = 6 * 3^n) at h
  have hpow : 3^(n-r) * 3^r = 3^n := by rw [← Nat.pow_add, Nat.sub_add_cancel hr]
  have hN : 0 < 3^(n-r) := Nat.pow_pos (by decide)
  by_cases hp : p = 0
  · have hv : 3^(n-r) * nonzeroSumCount r * 3 = 3^n * 2 := by simp only [hp, if_true] at h; omega
    rw [← hpow, Nat.mul_assoc, Nat.mul_assoc] at hv
    have hc := Nat.eq_of_mul_eq_mul_left hN hv
    have hr2 : r = 2 := by
      by_cases h1 : r = 1
      · rw [h1] at hc
        contradiction
      · by_cases h2 : r = 2
        · exact h2
        · have hh := nonzeroSumCount_strict r (by omega)
          omega
    exact Or.inl hr2
  · have hv : 3^(n-r) * nonzeroSumCount r = 3^n := by simp only [if_neg hp] at h; omega
    rw [← hpow] at hv
    have hc := Nat.eq_of_mul_eq_mul_left hN hv
    have hr1 : r = 1 := by
      by_cases hh : r = 1
      · exact hh
      · obtain ⟨j, hj⟩ : ∃ j, r = j+1 := ⟨r-1, by omega⟩
        have hn := nonzeroSumCount_succ j
        have hh' := nonzeroSumCount_pos j (by omega)
        rw [hj] at hc
        omega
    exact Or.inr ⟨hr1, by simpa [p, parityScalar, hr1] using hp⟩

end ViramelisI.Quadratic
