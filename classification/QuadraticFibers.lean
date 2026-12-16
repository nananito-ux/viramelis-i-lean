module
public import VertexDecomposition
public import GridInterpolation

@[expose] public section
namespace ViramelisI.Quadratic

def nonzeroLabels : List K := [1,2,3]

def QuadCoeffs.nonzeroCount (p : QuadCoeffs) : Nat :=
  nonzeroLabels.countP (fun x => p.at x != 0)

def fiberCount (a b c : K) : Nat :=
  if a = 0 then
    if b = 0 then (if c = 0 then 0 else 3)
    else (if c = 0 then 3 else 2)
  else
    if b = 0 then (if c = 0 then 3 else 2)
    else if c = 0 then 2
    else if mul a c = square b then 1 else 3

/-- Exact number of nonzero values on a nonzero-label fiber, for all coefficients. -/
theorem fiberCount_eq (a b c : K) :
    (QuadCoeffs.mk c b a).nonzeroCount = fiberCount a b c := by
  revert a b c
  decide +kernel

theorem fiberCount_eq_one_iff (a b c : K) :
    fiberCount a b c = 1 ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ mul a c = square b := by
  revert a b c
  decide +kernel

theorem fiberCount_eq_zero_iff (a b c : K) :
    fiberCount a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  revert a b c
  decide +kernel

theorem fiberCount_of_zero_quadratic (b c : K) (h : b ≠ 0) :
    2 ≤ fiberCount 0 b c := by
  simpa [fiberCount, h] using (show 2 ≤ (if c = 0 then 3 else 2) by split <;> decide)

theorem graph_fiber_count {V : Type} [DecidableEq V]
    (v : V) (d : K) (u : V → K) (es : List (Edge V)) :
    nonzeroLabels.countP (fun x => weightedGraph d (vertexUpdate v x u) es != 0) =
      let p := vertexCoeffs v d u es
      fiberCount p.quadratic p.linear p.constant := by
  have he : (fun x => weightedGraph d (vertexUpdate v x u) es != 0) =
      (fun x => (vertexCoeffs v d u es).at x != 0) := by
    funext x
    rw [vertexCoeffs_at]
  rw [he]
  exact fiberCount_eq _ _ _

/-- Interpolation specializes to the exact coefficients extracted from a graph fiber. -/
theorem graph_fiber_vanishes_iff {V : Type} [DecidableEq V]
    (v : V) (d : K) (u : V → K) (es : List (Edge V)) :
    (∀ x ∈ nonzeroLabels, weightedGraph d (vertexUpdate v x u) es = 0) ↔
      let p := vertexCoeffs v d u es
      p.constant = 0 ∧ p.linear = 0 ∧ p.quadratic = 0 := by
  let p := vertexCoeffs v d u es
  have as_eval (x : K) : p.at x = evalQuadratic p.constant p.linear p.quadratic x := rfl
  constructor
  · intro h
    have hh (x : K) (hx : x ∈ nonzeroLabels) :
        evalQuadratic p.constant p.linear p.quadratic x = evalQuadratic 0 0 0 x := by
      rw [← as_eval, vertexCoeffs_at, h x hx]
      exact (QuadCoeffs.zero_at x).symm
    exact quadratic_eq_of_three _ _ _ _ _ _ (hh 1 (by decide)) (hh 2 (by decide)) (hh 3 (by decide))
  · intro ⟨hc, hl, hq⟩ x _
    rw [← vertexCoeffs_at]
    change p.at x = 0
    rw [as_eval, hc, hl, hq]
    exact QuadCoeffs.zero_at x

end ViramelisI.Quadratic
