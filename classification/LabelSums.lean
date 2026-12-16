module
public import VertexDecomposition

@[expose] public section
namespace ViramelisI.Quadratic

/-- All sums of r nonzero field labels, with their ordered-assignment multiplicities. -/
def labelSums : Nat → List K
  | 0 => [0]
  | r+1 => ((labelSums r).map (add 1)) ++ ((labelSums r).map (add 2)) ++
    ((labelSums r).map (add 3))

def multiplicity (r : Nat) (k : K) : Nat := (labelSums r).countP (· == k)
def nonzeroSumCount (r : Nat) : Nat := (labelSums r).countP (· != 0)

private theorem add_eq_iff_eq_add (x y z : K) :
    (add x y == z) = (y == add x z) := by
  revert x y z; decide +kernel

theorem multiplicity_succ (r : Nat) (k : K) :
    multiplicity (r+1) k =
      multiplicity r (add 1 k) + multiplicity r (add 2 k) + multiplicity r (add 3 k) := by
  simp [multiplicity, labelSums, List.countP_map, add_eq_iff_eq_add, Function.comp_def, Nat.add_assoc]

theorem multiplicity_nonzero_uniform (r : Nat) :
    multiplicity r 1 = multiplicity r 2 ∧ multiplicity r 2 = multiplicity r 3 := by
  induction r with
  | zero => decide
  | succ r ih =>
    simp only [multiplicity_succ, show add 1 1 = 0 by decide, show add 2 1 = 3 by decide,
      show add 3 1 = 2 by decide, show add 1 2 = 3 by decide, show add 2 2 = 0 by decide,
      show add 3 2 = 1 by decide, show add 1 3 = 2 by decide, show add 2 3 = 1 by decide,
      show add 3 3 = 0 by decide]
    omega

private theorem histogram_nonzero (l : List K) :
    l.countP (· != 0) = l.countP (· == 1) + l.countP (· == 2) + l.countP (· == 3) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx : (if x != 0 then 1 else 0 : Nat) =
        (if x == 1 then 1 else 0) + (if x == 2 then 1 else 0) + (if x == 3 then 1 else 0) := by
      revert x
      decide +kernel
    simp only [List.countP_cons]
    omega

private theorem zeros_add_nonzeros (l : List K) :
    l.countP (· == 0) + l.countP (· != 0) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = 0 <;> simp [h] at * <;> omega

theorem labelSums_length (r : Nat) : (labelSums r).length = 3^r := by
  induction r with
  | zero => decide
  | succ r ih => simp [labelSums, ih, Nat.pow_succ]; omega

theorem nonzeroSumCount_succ (r : Nat) :
    nonzeroSumCount (r+1) + nonzeroSumCount r = 3^(r+1) := by
  have hzero : multiplicity (r+1) 0 = nonzeroSumCount r := by
    rw [multiplicity_succ]
    simp only [add_zero, multiplicity, nonzeroSumCount, histogram_nonzero]
  have h := zeros_add_nonzeros (labelSums (r+1))
  change multiplicity (r+1) 0 + nonzeroSumCount (r+1) = _ at h
  rw [hzero, labelSums_length] at h
  omega

/-- Integer form of the exact probability eta_r = (3/4)(1-(-1/3)^r). -/
theorem nonzeroSumCount_exact (r : Nat) :
    4 * (nonzeroSumCount r : Int) = 3 * ((3 : Int)^r - (-1 : Int)^r) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hn := nonzeroSumCount_succ r
    have hz : (nonzeroSumCount (r+1) : Int) + (nonzeroSumCount r : Int) =
        (3 : Int)^(r+1) := by exact_mod_cast hn
    simp only [Int.pow_succ] at hz ⊢
    omega

end ViramelisI.Quadratic
