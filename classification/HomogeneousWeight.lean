module
public import TwoCenterSecond

@[expose] public section
namespace ViramelisI.Quadratic

def linearValue : {n : Nat} → (Fin n → K) → (Fin n → K) → K
  | 0, _, _ => 0
  | _+1, a, x => add (linearValue (fun i => a i.succ) (fun i => x i.succ)) (mul (a 0) (x 0))

def supportSize : {n : Nat} → (Fin n → K) → Nat
  | 0, _ => 0
  | _+1, a => supportSize (fun i => a i.succ) + (a 0 != 0).toNat

theorem supportSize_le {n : Nat} (a : Fin n → K) : supportSize a ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have hh := ih (fun i => a i.succ)
    simp only [supportSize]
    have hb : (a 0 != 0).toNat ≤ 1 := by generalize (a 0 != 0) = b; cases b <;> decide
    omega

private theorem mul_zero_right (a : K) : mul a 0 = 0 := by revert a; decide +kernel
private theorem mul_zero_left (a : K) : mul 0 a = 0 := by revert a; decide +kernel

theorem linearValue_support_zero {n : Nat} (a : Fin n → K) (h : supportSize a = 0)
    (x : Fin n → K) : linearValue a x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [supportSize] at h
    have hh : (a 0 != 0).toNat = 0 := by omega
    have h0 : a 0 = 0 := by
      by_cases hg : a 0 = 0
      · exact hg
      · have hb := bne_iff_ne.mpr hg
        rw [hb] at hh
        contradiction
    simp [linearValue, h0, mul_zero_left, add_zero, ih (fun i => a i.succ) (by omega)]

private theorem sum_append_nat (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-- Multiplication by a nonzero coefficient permutes the three nonzero labels. -/
private theorem rotated_three (c : K) (hf : c ≠ 0) (f : K → Nat) (a : K) :
    f (add a (mul c 1)) + f (add a (mul c 2)) + f (add a (mul c 3)) =
      f (add 1 a) + f (add 2 a) + f (add 3 a) := by
  have hc : ∀ j : K, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide +kernel
  rcases hc c with rfl | rfl | rfl | rfl
  · contradiction
  all_goals
    simp only [show mul 1 1 = 1 by decide, show mul 1 2 = 2 by decide,
      show mul 1 3 = 3 by decide, show mul 2 1 = 2 by decide,
      show mul 2 2 = 3 by decide, show mul 2 3 = 1 by decide,
      show mul 3 1 = 3 by decide, show mul 3 2 = 1 by decide,
      show mul 3 3 = 2 by decide, add_comm a]
    all_goals omega

theorem linearValue_histogram {n : Nat} (a : Fin n → K) (f : K → Nat) :
    let r := supportSize a
    roleMass n (fun u => f (linearValue a (fun i => omegaPow (u i)))) =
      3^(n-r) * ((labelSums r).map f).sum := by
  induction n generalizing f with
  | zero => simp [roleMass, supportSize, linearValue, labelSums]
  | succ n ih =>
    let b (i : Fin n) := a i.succ
    let r := supportSize b
    have hr : r ≤ n := supportSize_le b
    have hlin (c : C) (u : Fin n → C) :
        linearValue a (fun i => omegaPow (Fin.cases c u i)) =
          add (linearValue b (fun i => omegaPow (u i))) (mul (a 0) (omegaPow c)) := by
      simp [linearValue, b]
    simp only [roleMass, hlin]
    by_cases h0 : a 0 = 0
    · simp only [h0, mul_zero_left, add_zero]
      rw [ih b f]
      change _ = _
      have hR : supportSize a = r := by simp [supportSize, h0, r, b, Bool.toNat]
      rw [hR]
      change 3^(n-r) * (List.map f (labelSums r)).sum + _ + _ = _
      have hex : n+1-r = (n-r)+1 := by omega
      rw [hex, Nat.pow_succ]
      simp only [Nat.mul_assoc, Nat.mul_comm, r]
      omega
    · have hbn := bne_iff_ne.mpr h0
      have hR : supportSize a = r+1 := by simp [supportSize, hbn, r, b, Bool.toNat]
      rw [ih b (fun x => f (add x (mul (a 0) (omegaPow 0)))),
          ih b (fun x => f (add x (mul (a 0) (omegaPow 1)))),
          ih b (fun x => f (add x (mul (a 0) (omegaPow 2))))]
      rw [hR, show n+1-(r+1) = n-r by omega]
      simp only [labelSums, List.map_append, List.map_map, sum_append_nat, ← Nat.mul_add]
      congr 1
      generalize labelSums r = xs
      induction xs with
      | nil => rfl
      | cons x xs h =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply,
          show omegaPow 0 = 1 by decide, show omegaPow 1 = 2 by decide,
          show omegaPow 2 = 3 by decide] at *
        have hh := rotated_three (a 0) h0 f x
        omega

def linMass {n : Nat} (a : Fin n → K) : Nat :=
  roleMass n (fun u => (linearValue a (fun i => omegaPow (u i)) != 0).toNat)

theorem linMass_exact {n : Nat} (a : Fin n → K) :
    linMass a = 3^(n-supportSize a) * nonzeroSumCount (supportSize a) := by
  simpa only [linMass, nonzeroSumCount, toNat_sum_count] using
    linearValue_histogram a (fun x => (x != 0).toNat)

theorem linMass_lower {n : Nat} (a : Fin n → K) (h : 0 < supportSize a) :
    2 * 3^n ≤ 3 * linMass a := by
  let r := supportSize a
  have hr : r ≤ n := supportSize_le a
  have hh : 2 * 3^r ≤ 3 * nonzeroSumCount r := by
    by_cases h1 : r = 1
    · rw [h1]; decide +kernel
    · exact nonzeroSumCount_ge r (by omega)
  have hm := Nat.mul_le_mul_left (3^(n-r)) hh
  rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 2, Nat.mul_assoc, ← Nat.pow_add,
    Nat.sub_add_cancel hr] at hm
  rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 3, Nat.mul_assoc] at hm
  simpa only [linMass_exact, r] using hm

theorem linMass_upper_dense {n : Nat} (a : Fin n → K) (h : 2 ≤ supportSize a) :
    9 * linMass a ≤ 7 * 3^n := by
  let r := supportSize a
  have hr : r ≤ n := supportSize_le a
  have hh : 9 * nonzeroSumCount r ≤ 7 * 3^r := by
    by_cases h2 : r = 2
    · rw [h2]; decide +kernel
    · obtain ⟨j,hj⟩ : ∃ j, r = j+1 := ⟨r-1, by omega⟩
      have ht := nonzeroSumCount_ge j (by omega)
      have hh := nonzeroSumCount_succ j
      rw [hj, Nat.pow_succ]
      rw [Nat.pow_succ] at hh
      omega
  have hm := Nat.mul_le_mul_left (3^(n-r)) hh
  rw [← Nat.mul_assoc (3^(n-r)) 7 _, Nat.mul_comm (3^(n-r)) 7, Nat.mul_assoc, ← Nat.pow_add,
    Nat.sub_add_cancel hr] at hm
  rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 9, Nat.mul_assoc] at hm
  simpa only [linMass_exact, r] using hm

theorem linMass_one {n : Nat} (a : Fin n → K) (h : supportSize a = 1) : linMass a = 3^n := by
  have hs := supportSize_le a
  rw [h] at hs
  rw [linMass_exact, h, show nonzeroSumCount 1 = 3 by decide +kernel]
  rw [← Nat.pow_succ]
  exact congrArg (fun r => (3 : Nat)^r) (Nat.sub_add_cancel hs)

inductive HQuad : Nat → Type where
  | base : HQuad 0
  | step {n : Nat} (a : K) (A : Fin n → K) (B : HQuad n) : HQuad (n+1)

def HQuad.eval : {n : Nat} → HQuad n → (Fin n → K) → K
  | 0, .base, _ => 0
  | _+1, .step a A B, x =>
    let u := fun j => x j.succ
    (QuadCoeffs.mk (B.eval u) (linearValue A u) a).at (x 0)

def HQuad.score {n : Nat} (p : HQuad n) (u : Fin n → C) : Nat :=
  (p.eval (fun i => omegaPow (u i)) != 0).toNat

def HQuad.mass {n : Nat} (p : HQuad n) : Nat := roleMass n p.score

def HQuad.fiber {n : Nat} (a : K) (A : Fin n → K) (B : HQuad n) (u : Fin n → C) : Nat :=
  let z := fun i => omegaPow (u i)
  fiberCount a (linearValue A z) (B.eval z)

theorem HQuad.mass_step {n : Nat} (a : K) (A : Fin n → K) (B : HQuad n) :
    (HQuad.step a A B).mass = roleMass n (HQuad.fiber a A B) := by
  let F (c : C) (u : Fin n → C) := (HQuad.step a A B).score (Fin.cases c u)
  have hh (u : Fin n → C) : F 0 u + F 1 u + F 2 u = HQuad.fiber a A B u := by
    let z := fun i => omegaPow (u i)
    let p : QuadCoeffs := ⟨B.eval z, linearValue A z, a⟩
    simp only [F, HQuad.score, HQuad.eval, Fin.cases_zero, Fin.cases_succ, HQuad.fiber]
    change (p.at (omegaPow 0) != 0).toNat + (p.at (omegaPow 1) != 0).toNat +
      (p.at (omegaPow 2) != 0).toNat = fiberCount a (linearValue A z) (B.eval z)
    have hperm := weighted_fiber_permutation 0 (fun x => p.at x != 0)
    have hz : ∀ c : C, ViramelisI.Quadratic.z 0 c = omegaPow c := by decide +kernel
    simp only [hz] at hperm
    exact hperm.trans (fiberCount_eq _ _ _)
  have hm := roleMass_congr n hh
  rw [roleMass_add, roleMass_add] at hm
  exact hm

private theorem fiber_with_square (a b c : K) (h : a ≠ 0) : 1 ≤ fiberCount a b c := by
  revert a b c; decide +kernel

private theorem fiber_without_square (b c : K) : 2 * (b != 0).toNat ≤ fiberCount 0 b c := by
  revert b c; decide +kernel

private theorem fiber_constant (c : K) : fiberCount 0 0 c = 3 * (c != 0).toNat := by
  revert c; decide +kernel

theorem HQuad.mass_lin_branch {n : Nat} (A : Fin n → K) (B : HQuad n)
    (h : 0 < supportSize A) : 4 * 3^(n+1) ≤ 9 * (HQuad.step 0 A B).mass := by
  have hh (u : Fin n → C) :
      2 * (linearValue A (fun i => omegaPow (u i)) != 0).toNat ≤ HQuad.fiber 0 A B u :=
    fiber_without_square _ _
  have hm := roleMass_le n _ _ hh
  rw [roleMass_mul, ← HQuad.mass_step] at hm
  change 2 * linMass A ≤ _ at hm
  have hl := linMass_lower A h
  rw [Nat.pow_succ]
  omega

theorem HQuad.mass_lift {n : Nat} (A : Fin n → K) (B : HQuad n)
    (h : supportSize A = 0) : (HQuad.step 0 A B).mass = 3 * B.mass := by
  rw [HQuad.mass_step]
  have hh (u : Fin n → C) : HQuad.fiber 0 A B u = 3 * B.score u := by
    simp only [HQuad.fiber, linearValue_support_zero A h, fiber_constant, HQuad.score]
  rw [roleMass_congr n hh, roleMass_mul]
  rfl

theorem HQuad.mass_square_branch {n : Nat} (a : K) (A : Fin n → K) (B : HQuad n)
    (ha : a ≠ 0) : 3^(n+1) ≤ 3 * (HQuad.step a A B).mass := by
  have hh (u : Fin n → C) : 1 ≤ HQuad.fiber a A B u := fiber_with_square _ _ _ ha
  have hm := roleMass_le n _ _ hh
  rw [roleMass_one, ← HQuad.mass_step] at hm
  rw [Nat.pow_succ]
  omega

/-- Every homogeneous quadratic nonzero on the grid has weight at least 1/3. -/
theorem HQuad.mass_positive_lower {n : Nat} (p : HQuad n) (h : 0 < p.mass) :
    3^n ≤ 3 * p.mass := by
  induction p with
  | base => exact (by contradiction)
  | @step n a A B ih =>
    by_cases ha : a = 0
    · subst a
      by_cases h0 : supportSize A = 0
      · rw [HQuad.mass_lift A B h0] at *
        have hh := ih (by omega)
        rw [Nat.pow_succ]
        omega
      · have hh := HQuad.mass_lin_branch A B (by omega)
        omega
    · exact HQuad.mass_square_branch a A B ha

end ViramelisI.Quadratic
