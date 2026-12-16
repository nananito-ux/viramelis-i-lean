module
public import ResidualGap
public import TensorMonomials

@[expose] public section
namespace ViramelisI.Quadratic

theorem supportSize_zero (n : Nat) : supportSize (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [supportSize, ih, Bool.toNat]

def HQuad.zero : (n : Nat) → HQuad n
  | 0 => .base
  | n+1 => .step 0 (fun _ => 0) (.zero n)

theorem HQuad.eval_zero {n : Nat} (x : Fin n → K) : (HQuad.zero n).eval x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [HQuad.zero, HQuad.eval, ih]
    rw [linearValue_support_zero _ (supportSize_zero n)]
    exact QuadCoeffs.zero_at _

def HQuad.add : {n : Nat} → HQuad n → HQuad n → HQuad n
  | 0, .base, .base => .base
  | _+1, .step a A B, .step a' A' B' => .step
      (ViramelisI.Quadratic.add a a') (fun i => ViramelisI.Quadratic.add (A i) (A' i)) (B.add B')

theorem linearValue_add {n : Nat} (a b x : Fin n → K) :
    linearValue (fun i => add (a i) (b i)) x = add (linearValue a x) (linearValue b x) := by
  induction n with
  | zero => exact (zero_add 0).symm
  | succ n ih => simp only [linearValue, ih, add_mul, field_add_interchange]

theorem HQuad.eval_add {n : Nat} (p q : HQuad n) (x : Fin n → K) :
    (p.add q).eval x = ViramelisI.Quadratic.add (p.eval x) (q.eval x) := by
  induction p with
  | base => cases q; exact (zero_add 0).symm
  | step a A B ih =>
    cases q with
    | step a' A' B' =>
      simp only [HQuad.add, HQuad.eval, ih, linearValue_add]
      exact QuadCoeffs.plus_at ⟨_,_,_⟩ ⟨_,_,_⟩ _

theorem linearValue_scale {n : Nat} (a x : Fin n → K) (c : K) :
    linearValue (fun i => mul c (a i)) x = mul c (linearValue a x) := by
  induction n with
  | zero =>
    change 0 = mul c 0
    revert c; decide +kernel
  | succ n ih => simp only [linearValue, ih, mul_assoc, mul_add]

def delta {n : Nat} (v : Fin n) (c : K) (i : Fin n) : K := if i = v then c else 0

private theorem delta_zero_tail {n : Nat} (c : K) : (fun i : Fin n => delta 0 c i.succ) = fun _ => 0 := by
  funext i
  simp [delta, Fin.succ_ne_zero]

private theorem delta_succ_tail {n : Nat} (v : Fin n) (c : K) :
    (fun i : Fin n => delta v.succ c i.succ) = delta v c := by
  funext i
  simp [delta]

theorem linearValue_delta {n : Nat} (v : Fin n) (c : K) (x : Fin n → K) :
    linearValue (delta v c) x = mul c (x v) := by
  induction n with
  | zero => exact Fin.elim0 v
  | succ n ih =>
    refine Fin.cases ?_ (fun w => ?_) v
    · unfold linearValue
      rw [delta_zero_tail, linearValue_support_zero _ (supportSize_zero n), zero_add]
      simp [delta]
    · have hp : (0 : Fin (n+1)) ≠ w.succ := Ne.symm (Fin.succ_ne_zero w)
      have hz (a : K) : mul 0 a = 0 := by revert a; decide +kernel
      unfold linearValue
      rw [delta_succ_tail, ih]
      simp [delta, hp, hz, add_zero]

def HQuad.prodLinear : {n : Nat} → (Fin n → K) → (Fin n → K) → HQuad n
  | 0, _, _ => .base
  | _+1, a, b => .step (mul (a 0) (b 0))
      (fun i => ViramelisI.Quadratic.add (mul (a 0) (b i.succ)) (mul (b 0) (a i.succ)))
      (.prodLinear (fun i => a i.succ) (fun i => b i.succ))

private theorem product_collect (a b c d x : K) :
    (QuadCoeffs.mk (mul c d) (add (mul a d) (mul b c)) (mul a b)).at x =
      mul (add c (mul a x)) (add d (mul b x)) := by
  rw [add_mul, mul_add, mul_add]
  simp only [QuadCoeffs.at, square, add_mul, mul_assoc]
  have h (x y z : K) : mul x (mul y z) = mul y (mul x z) := by
    rw [← mul_assoc, ← mul_assoc, mul_comm x y]
  rw [h a d, h b c, h x b]
  simp only [add_assoc, add_comm]
  rw [h d a, mul_comm d x]

theorem HQuad.eval_prodLinear {n : Nat} (a b x : Fin n → K) :
    (HQuad.prodLinear a b).eval x = mul (linearValue a x) (linearValue b x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [HQuad.prodLinear, HQuad.eval, ih, linearValue_add, linearValue_scale]
    exact product_collect _ _ _ _ _

def HQuad.edge {n : Nat} (d : K) (e : Edge (Fin n)) : HQuad n :=
  (HQuad.prodLinear (delta e.1 1) (delta e.2 1)).addSquares
    (fun i => ViramelisI.Quadratic.add (delta e.1 d i) (delta e.2 d i))

private theorem squareSum_eq_linear {n : Nat} (a x : Fin n → K) :
    squareSum a x = linearValue a (fun i => square (x i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [squareSum, linearValue, ih]

private theorem squareSum_delta {n : Nat} (v : Fin n) (c : K) (x : Fin n → K) :
    squareSum (delta v c) x = mul c (square (x v)) := by
  rw [squareSum_eq_linear, linearValue_delta]

private theorem squareSum_add {n : Nat} (a b x : Fin n → K) :
    squareSum (fun i => add (a i) (b i)) x = add (squareSum a x) (squareSum b x) := by
  induction n with
  | zero => exact (zero_add 0).symm
  | succ n ih => simp only [squareSum, ih, add_mul, field_add_interchange]

theorem HQuad.eval_edge {n : Nat} (d : K) (e : Edge (Fin n)) (x : Fin n → K) :
    (HQuad.edge d e).eval x = edgeWeight d (x e.1) (x e.2) := by
  have one_mul (x : K) : mul 1 x = x := by revert x; decide +kernel
  simp only [HQuad.edge, HQuad.eval_addSquares, HQuad.eval_prodLinear, linearValue_delta,
    squareSum_add, squareSum_delta, one_mul, edgeWeight]

def HQuad.graph {n : Nat} (d : K) (es : List (Edge (Fin n))) : HQuad n :=
  es.foldr (fun e acc => acc.add (HQuad.edge d e)) (.zero n)

theorem HQuad.eval_graph {n : Nat} (d : K) (es : List (Edge (Fin n))) (x : Fin n → K) :
    (HQuad.graph d es).eval x = weightedGraph d x es := by
  induction es with
  | nil => exact HQuad.eval_zero _
  | cons e rest ih =>
    change ((HQuad.graph d rest).add (HQuad.edge d e)).eval x =
      ViramelisI.Quadratic.add (weightedGraph d x rest) (edgeWeight d (x e.1) (x e.2))
    rw [HQuad.eval_add, HQuad.eval_edge, ih]

def GridPoly.constant : (n : Nat) → K → GridPoly n
  | 0, a => .scalar a
  | n+1, a => .step (.constant n a) (.zero n) (.zero n)

theorem GridPoly.evalK_constant {n : Nat} (a : K) (x : Fin n → K) :
    (GridPoly.constant n a).evalK x = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [GridPoly.constant, GridPoly.evalK, GridPoly.evalK_zero, ih]
    have h : ∀ a x : K, evalQuadratic a 0 0 x = a := by decide +kernel
    exact h _ _

def GridPoly.linear : {n : Nat} → (Fin n → K) → GridPoly n
  | 0, _ => .scalar 0
  | n+1, a => .step (.linear (fun i => a i.succ)) (.constant n (a 0)) (.zero n)

theorem GridPoly.evalK_linear {n : Nat} (a x : Fin n → K) :
    (GridPoly.linear a).evalK x = linearValue a x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [GridPoly.linear, GridPoly.evalK, GridPoly.evalK_zero, GridPoly.evalK_constant, ih, linearValue]
    have h : ∀ a b x : K, evalQuadratic a b 0 x = ViramelisI.Quadratic.add a (mul b x) := by decide +kernel
    exact h _ _ _

def HQuad.grid : {n : Nat} → HQuad n → GridPoly n
  | 0, .base => .scalar 0
  | n+1, .step a A B => .step B.grid (.linear A) (.constant n a)

theorem HQuad.eval_grid {n : Nat} (p : HQuad n) (u : Fin n → K) : p.grid.evalK u = p.eval u := by
  induction p with
  | base => rfl
  | step a A B ih =>
    simp only [HQuad.grid, HQuad.eval, GridPoly.evalK, GridPoly.evalK_linear, GridPoly.evalK_constant, ih]
    rfl

theorem HQuad.eval_all_of_mass_zero {n : Nat} (p : HQuad n) (h : p.mass = 0) (u : Fin n → K) :
    p.eval u = 0 := by
  rw [← HQuad.eval_grid]
  exact p.grid.vanishes_on_grid_vanishes_everywhere (fun x => (HQuad.eval_grid p _).trans (p.eval_of_mass_zero h x)) u

theorem graphNonzeroCount_as_mass {n : Nat} (k : C) (g : Option C)
    (es : List (Edge (Fin n))) :
    graphNonzeroCount k g es = (HQuad.graph (square (t k g)) es).mass := by
  let p := HQuad.graph (square (t k g)) es
  have h (u : Fin n → C) :
      (graphForm k g u es != 0).toNat = p.score (roleShift (0-(k+k)) u) := by
    simp only [HQuad.score, p, HQuad.eval_graph, graphForm_eq_weighted, roleShift, z]
    congr 3
    funext j
    have hh : ∀ a b : C, a - (b+b) = a + (0-(b+b)) := by decide +kernel
    exact congrArg omegaPow (hh (u j) k)
  rw [graphNonzeroCount, roleMass_congr n h, roleMass_shift]
  rfl

end ViramelisI.Quadratic
