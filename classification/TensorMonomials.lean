module
public import GridInterpolation
public import VertexDecomposition

@[expose] public section
namespace ViramelisI.Quadratic

def GridPoly.evalK : {n : Nat} → GridPoly n → (Fin n → K) → K
  | 0, .scalar a, _ => a
  | _+1, .step a b c, x =>
    evalQuadratic (a.evalK fun j => x j.succ)
      (b.evalK fun j => x j.succ) (c.evalK fun j => x j.succ) (x 0)

theorem GridPoly.evalK_on_grid {n : Nat} (p : GridPoly n) (x : Fin n → C) :
    p.evalK (fun j => omegaPow (x j)) = p.eval x := by
  induction p with
  | scalar => rfl
  | step a b c ia ib ic =>
    simp only [GridPoly.evalK, GridPoly.eval]
    rw [ia, ib, ic]

theorem GridPoly.evalK_zero (n : Nat) (x : Fin n → K) :
    (GridPoly.zero n).evalK x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [GridPoly.zero, GridPoly.evalK, ih]
    have h : ∀ x : K, evalQuadratic 0 0 0 x = 0 := by decide +kernel
    exact h _

theorem GridPoly.vanishes_on_grid_vanishes_everywhere {n : Nat} (p : GridPoly n)
    (h : ∀ x : Fin n → C, p.evalK (fun j => omegaPow (x j)) = 0) :
    ∀ x : Fin n → K, p.evalK x = 0 := by
  have hp := p.eq_zero_of_eval_zero (fun x => (p.evalK_on_grid x).symm.trans (h x))
  intro x
  rw [hp, GridPoly.evalK_zero]

def GridPoly.add : {n : Nat} → GridPoly n → GridPoly n → GridPoly n
  | 0, .scalar a, .scalar b => .scalar (ViramelisI.Quadratic.add a b)
  | _+1, .step a b c, .step a' b' c' => .step (a.add a') (b.add b') (c.add c')

theorem GridPoly.evalK_add {n : Nat} (p q : GridPoly n) (x : Fin n → K) :
    (p.add q).evalK x = ViramelisI.Quadratic.add (p.evalK x) (q.evalK x) := by
  induction p with
  | scalar a => cases q; rfl
  | step a b c ia ib ic =>
    cases q with
    | step a' b' c' =>
      simp only [GridPoly.add, GridPoly.evalK, ia, ib, ic]
      exact QuadCoeffs.plus_at ⟨_,_,_⟩ ⟨_,_,_⟩ _

def degreePower (d : C) (x : K) : K :=
  if d = 0 then 1 else if d = 1 then x else square x

def monomialValue : {n : Nat} → (Fin n → C) → (Fin n → K) → K → K
  | 0, _, _, c => c
  | _+1, d, x, c => mul (monomialValue (fun j => d j.succ) (fun j => x j.succ) c)
      (degreePower (d 0) (x 0))

def GridPoly.monomial : {n : Nat} → (Fin n → C) → K → GridPoly n
  | 0, _, c => .scalar c
  | n+1, d, c =>
    let p : GridPoly n := .monomial (fun j => d j.succ) c
    let z := GridPoly.zero n
    if d 0 = 0 then .step p z z else if d 0 = 1 then .step z p z else .step z z p

private theorem eval_base (a x : K) : evalQuadratic a 0 0 x = mul a 1 := by
  revert a x; decide +kernel
private theorem eval_linear (a x : K) : evalQuadratic 0 a 0 x = mul a x := by
  revert a x; decide +kernel
private theorem eval_square (a x : K) : evalQuadratic 0 0 a x = mul a (square x) := by
  revert a x; decide +kernel

theorem GridPoly.evalK_monomial {n : Nat} (d : Fin n → C) (a : K) (x : Fin n → K) :
    (GridPoly.monomial d a).evalK x = monomialValue d x a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h0 : d 0 = 0
    · simp [GridPoly.monomial, GridPoly.evalK, h0, GridPoly.evalK_zero, ih, monomialValue,
        degreePower, eval_base]
    · by_cases h1 : d 0 = 1
      · simp [GridPoly.monomial, GridPoly.evalK, h1, GridPoly.evalK_zero, ih,
          monomialValue, degreePower, eval_linear]
      · simp [GridPoly.monomial, GridPoly.evalK, h0, h1, GridPoly.evalK_zero, ih,
          monomialValue, degreePower, eval_square]

def GridPoly.ofMonomials {n : Nat} (ms : List ((Fin n → C) × K)) : GridPoly n :=
  ms.foldr (fun m p => (GridPoly.monomial m.1 m.2).add p) (.zero n)

theorem GridPoly.evalK_ofMonomials {n : Nat} (ms : List ((Fin n → C) × K)) (x : Fin n → K) :
    (GridPoly.ofMonomials ms).evalK x =
      ms.foldr (fun m s => ViramelisI.Quadratic.add (monomialValue m.1 x m.2) s) 0 := by
  induction ms with
  | nil => exact GridPoly.evalK_zero _ _
  | cons m ms ih =>
    change ((GridPoly.monomial m.1 m.2).add (GridPoly.ofMonomials ms)).evalK x = _
    rw [GridPoly.evalK_add, GridPoly.evalK_monomial, ih]
    rfl

end ViramelisI.Quadratic
