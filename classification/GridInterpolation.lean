module
public import QuadraticGF4

@[expose] public section
namespace ViramelisI.Quadratic

def evalQuadratic (a b c x : K) : K :=
  add a (add (mul b x) (mul c (square x)))

/-- Univariate interpolation over the three nonzero elements, checked by the kernel. -/
theorem quadratic_eq_of_three (a b c a' b' c' : K)
    (h1 : evalQuadratic a b c 1 = evalQuadratic a' b' c' 1)
    (h2 : evalQuadratic a b c 2 = evalQuadratic a' b' c' 2)
    (h3 : evalQuadratic a b c 3 = evalQuadratic a' b' c' 3) :
    a = a' ∧ b = b' ∧ c = c' := by
  revert a b c a' b' c'
  decide +kernel

/-- Coefficient tensor for polynomials of individual degree at most two. -/
inductive GridPoly : Nat → Type where
  | scalar (a : K) : GridPoly 0
  | step {n : Nat} (a b c : GridPoly n) : GridPoly (n+1)

def GridPoly.eval : {n : Nat} → GridPoly n → (Fin n → C) → K
  | 0, .scalar a, _ => a
  | _+1, .step a b c, x =>
    evalQuadratic (a.eval fun j => x j.succ)
      (b.eval fun j => x j.succ) (c.eval fun j => x j.succ) (omegaPow (x 0))

/-- The nonzero grid determines every coefficient, for arbitrary dimension. -/
theorem GridPoly.ext_eval {n : Nat} (p q : GridPoly n)
    (h : ∀ x, p.eval x = q.eval x) : p = q := by
  induction p with
  | scalar a =>
    cases q with
    | scalar b =>
      have hab : a = b := h (fun i => Fin.elim0 i)
      cases hab
      rfl
  | @step n a b c iha ihb ihc =>
    cases q with
    | step a' b' c' =>
      have hco (x : Fin n → C) :
          a.eval x = a'.eval x ∧ b.eval x = b'.eval x ∧ c.eval x = c'.eval x := by
        have htest (j : C) :
            evalQuadratic (a.eval x) (b.eval x) (c.eval x) (omegaPow j) =
              evalQuadratic (a'.eval x) (b'.eval x) (c'.eval x) (omegaPow j) := by
          simpa [GridPoly.eval] using h (Fin.cases j x)
        exact quadratic_eq_of_three _ _ _ _ _ _ (htest 0) (htest 1) (htest 2)
      have ha := iha a' (fun x => (hco x).1)
      have hb := ihb b' (fun x => (hco x).2.1)
      have hc := ihc c' (fun x => (hco x).2.2)
      subst a' b' c'
      rfl

def GridPoly.zero : (n : Nat) → GridPoly n
  | 0 => .scalar 0
  | n+1 => .step (.zero n) (.zero n) (.zero n)

theorem GridPoly.eval_zero (n : Nat) (x : Fin n → C) :
    (GridPoly.zero n).eval x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change evalQuadratic ((GridPoly.zero n).eval (fun j => x j.succ))
      ((GridPoly.zero n).eval (fun j => x j.succ))
      ((GridPoly.zero n).eval (fun j => x j.succ)) (omegaPow (x 0)) = 0
    rw [ih]
    revert x
    have hz (y : K) : evalQuadratic 0 0 0 y = 0 := by
      revert y
      decide +kernel
    intro x
    exact hz _

theorem GridPoly.eq_zero_of_eval_zero {n : Nat} (p : GridPoly n)
    (h : ∀ x, p.eval x = 0) : p = GridPoly.zero n :=
  GridPoly.ext_eval p (.zero n) (fun x => (h x).trans (GridPoly.eval_zero n x).symm)

end ViramelisI.Quadratic
