module
public import HomogeneousWeight

@[expose] public section
namespace ViramelisI.Quadratic

def inv (x : K) : K := square x

def HQuad.addSquares : {n : Nat} → HQuad n → (Fin n → K) → HQuad n
  | 0, .base, _ => .base
  | _+1, .step a A B, s => .step (add a (s 0)) A (B.addSquares (fun v => s v.succ))

def squareSum : {n : Nat} → (Fin n → K) → (Fin n → K) → K
  | 0, _, _ => 0
  | _+1, s, x => add (squareSum (fun v => s v.succ) (fun v => x v.succ))
      (mul (s 0) (square (x 0)))

private theorem quad_diag_exchange (a b c d e x : K) :
    (QuadCoeffs.mk (add c d) b (add a e)).at x =
      add ((QuadCoeffs.mk c b a).at x) (add d (mul e (square x))) := by
  -- Pointwise algebra, using distributivity and associativity in the four-element field.
  simp only [QuadCoeffs.at, add_mul]
  simp only [add_assoc, show ∀ a b c, add a (add b c) = add b (add a c) by
    intro a b c; rw [← add_assoc, add_comm a b, add_assoc]]

theorem HQuad.eval_addSquares {n : Nat} (p : HQuad n) (s x : Fin n → K) :
    (p.addSquares s).eval x = add (p.eval x) (squareSum s x) := by
  induction p with
  | base => exact (zero_add 0).symm
  | step a A B ih =>
    simp only [HQuad.addSquares, HQuad.eval, squareSum]
    rw [ih]
    exact quad_diag_exchange _ _ _ _ _ _

private theorem scale_square_sum (c a b x : K) :
    add (mul c (square a)) (mul (mul c (square b)) (square x)) =
      mul c (square (add a (mul b x))) := by revert c a b x; decide +kernel

theorem squareSum_from_linear {n : Nat} (c : K) (A x : Fin n → K) :
    squareSum (fun v => mul c (square (A v))) x = mul c (square (linearValue A x)) := by
  induction n with
  | zero =>
    change 0 = mul c (square 0)
    revert c; decide +kernel
  | succ n ih =>
    simp only [squareSum, linearValue, ih]
    exact scale_square_sum _ _ _ _

def HQuad.residual {n : Nat} (a : K) (A : Fin n → K) (B : HQuad n) : HQuad n :=
  B.addSquares (fun v => mul (inv a) (square (A v)))

theorem HQuad.eval_residual {n : Nat} (a : K) (A : Fin n → K) (B : HQuad n)
    (x : Fin n → K) :
    (HQuad.residual a A B).eval x =
      add (B.eval x) (mul (inv a) (square (linearValue A x))) := by
  rw [HQuad.residual, HQuad.eval_addSquares, squareSum_from_linear]

private theorem residual_fiber_lower (a b c : K) (ha : a ≠ 0) :
    1 + (add c (mul (inv a) (square b)) != 0).toNat ≤ fiberCount a b c := by
  revert a b c; decide +kernel

private theorem residual_zero_fiber (a b c : K) (ha : a ≠ 0)
    (h : add c (mul (inv a) (square b)) = 0) :
    fiberCount a b c + 2 * (b != 0).toNat = 3 := by
  revert a b c; decide +kernel

theorem HQuad.residual_mass_lower {n : Nat} (a : K) (A : Fin n → K) (B : HQuad n) (ha : a ≠ 0) :
    3^n + (HQuad.residual a A B).mass ≤ (HQuad.step a A B).mass := by
  have hh (u : Fin n → C) : 1 + (HQuad.residual a A B).score u ≤ HQuad.fiber a A B u := by
    simp only [HQuad.score, HQuad.eval_residual, HQuad.fiber]
    exact residual_fiber_lower _ _ _ ha
  have hm := roleMass_le n _ _ hh
  rw [roleMass_add, roleMass_one, ← HQuad.mass_step] at hm
  exact hm

theorem HQuad.eval_of_mass_zero {n : Nat} (p : HQuad n) (h : p.mass = 0) (u : Fin n → C) :
    p.eval (fun v => omegaPow (u v)) = 0 := by
  have hh : roleMass n (fun _ => 0) = 0 := by
    simpa using roleMass_mul n 0 (fun _ => 1)
  have he : roleMass n (fun _ => 0) = roleMass n p.score := by rw [hh]; exact h.symm
  have hu := roleMass_eq_of_le_eq _ _ (fun _ => Nat.zero_le _) he u
  change 0 = (p.eval (fun v => omegaPow (u v)) != 0).toNat at hu
  by_cases hv : p.eval (fun v => omegaPow (u v)) = 0
  · exact hv
  · rw [bne_iff_ne.mpr hv] at hu
    contradiction

theorem HQuad.mass_residual_zero {n : Nat} (a : K) (A : Fin n → K) (B : HQuad n)
    (ha : a ≠ 0) (h : (HQuad.residual a A B).mass = 0) :
    (HQuad.step a A B).mass + 2 * linMass A = 3^(n+1) := by
  have hh (u : Fin n → C) :
      HQuad.fiber a A B u + 2 * (linearValue A (fun v => omegaPow (u v)) != 0).toNat = 3 := by
    have hz := HQuad.eval_of_mass_zero _ h u
    rw [HQuad.eval_residual] at hz
    exact residual_zero_fiber _ _ _ ha hz
  have hm := roleMass_congr n hh
  rw [roleMass_add, roleMass_mul, ← HQuad.mass_step] at hm
  have ht := roleMass_mul n 3 (fun _ => 1)
  rw [roleMass_one] at ht
  simp only [Nat.mul_one] at ht
  rw [ht, Nat.mul_comm 3, ← Nat.pow_succ] at hm
  exact hm

/-- In a square branch the only source of weight 1/3 is a vanishing residual
    and a single nonzero linear coefficient. For a nonzero residual the lower
    bound is 4/9, with weight 1/3 of the residual necessary at equality. -/
theorem HQuad.square_branch_gap {n : Nat} (a : K) (A : Fin n → K) (B : HQuad n) (ha : a ≠ 0) :
    (3 * (HQuad.step a A B).mass = 3^(n+1) ∧ supportSize A = 1 ∧
       (HQuad.residual a A B).mass = 0) ∨
    (4 * 3^(n+1) ≤ 9 * (HQuad.step a A B).mass ∧
      (9 * (HQuad.step a A B).mass = 4 * 3^(n+1) →
        3 * (HQuad.residual a A B).mass = 3^n)) := by
  by_cases hz : (HQuad.residual a A B).mass = 0
  · have hm := HQuad.mass_residual_zero a A B ha hz
    by_cases h1 : supportSize A = 1
    · have hL := linMass_one A h1
      refine Or.inl ⟨?_, h1, hz⟩
      rw [hL, Nat.pow_succ] at hm
      rw [Nat.pow_succ]
      omega
    · refine Or.inr ⟨?_, ?_⟩
      · by_cases h0 : supportSize A = 0
        · have hb : linMass A = 0 := by
            rw [linMass_exact, h0, show nonzeroSumCount 0 = 0 by decide +kernel, Nat.mul_zero]
          rw [hb] at hm
          omega
        · have hb := linMass_upper_dense A (by omega)
          rw [Nat.pow_succ] at hm ⊢
          omega
      · intro he
        by_cases h0 : supportSize A = 0
        · have hb : linMass A = 0 := by
            rw [linMass_exact, h0, show nonzeroSumCount 0 = 0 by decide +kernel, Nat.mul_zero]
          have hn : 0 < 3^(n+1) := Nat.pow_pos (by decide)
          rw [hb] at hm
          omega
        · have hb := linMass_upper_dense A (by omega)
          have hn : 0 < 3^n := Nat.pow_pos (by decide)
          rw [Nat.pow_succ] at hm he
          omega
  · have hd := HQuad.mass_positive_lower _ (by omega : 0 < (HQuad.residual a A B).mass)
    have hm := HQuad.residual_mass_lower a A B ha
    refine Or.inr ⟨?_, ?_⟩
    · rw [Nat.pow_succ]; omega
    · intro he
      rw [Nat.pow_succ] at he
      omega

/-- Weight dichotomy in arbitrary dimension. -/
theorem HQuad.mass_gap {n : Nat} (p : HQuad n) (h : 0 < p.mass) :
    3 * p.mass = 3^n ∨ 4 * 3^n ≤ 9 * p.mass := by
  induction p with
  | base => contradiction
  | @step n a A B ih =>
    by_cases ha : a = 0
    · subst a
      by_cases h0 : supportSize A = 0
      · rw [HQuad.mass_lift A B h0] at *
        have hh := ih (by omega)
        rw [Nat.pow_succ]
        omega
      · exact Or.inr (HQuad.mass_lin_branch A B (by omega))
    · obtain hh | hh := HQuad.square_branch_gap a A B ha
      · exact Or.inl hh.1
      · exact Or.inr hh.1

end ViramelisI.Quadratic
