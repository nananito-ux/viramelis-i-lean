module
public import QuadraticGF4

@[expose] public section
namespace ViramelisI.Quadratic

theorem add_zero (a : K) : add a 0 = a := by revert a; decide +kernel
theorem zero_add (a : K) : add 0 a = a := by revert a; decide +kernel
theorem add_self (a : K) : add a a = 0 := by revert a; decide +kernel
theorem add_comm (a b : K) : add a b = add b a := by revert a b; decide +kernel
theorem add_assoc (a b c : K) : add (add a b) c = add a (add b c) := by
  revert a b c; decide +kernel
theorem mul_comm (a b : K) : mul a b = mul b a := by revert a b; decide +kernel
theorem mul_assoc (a b c : K) : mul (mul a b) c = mul a (mul b c) := by
  revert a b c; decide +kernel
theorem mul_add (a b c : K) : mul a (add b c) = add (mul a b) (mul a c) := by
  revert a b c; decide +kernel
theorem add_mul (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  revert a b c; decide +kernel

structure QuadCoeffs where
  constant : K
  linear : K
  quadratic : K

def QuadCoeffs.zero : QuadCoeffs := ⟨0, 0, 0⟩
def QuadCoeffs.plus (p q : QuadCoeffs) : QuadCoeffs :=
  ⟨add p.constant q.constant, add p.linear q.linear, add p.quadratic q.quadratic⟩
def QuadCoeffs.at (p : QuadCoeffs) (x : K) : K :=
  add p.constant (add (mul p.linear x) (mul p.quadratic (square x)))

theorem QuadCoeffs.zero_at (x : K) : QuadCoeffs.zero.at x = 0 := by
  revert x; decide +kernel

private theorem combine (a b c a' b' c' : K) :
    add (add a a') (add (add b b') (add c c')) =
      add (add a (add b c)) (add a' (add b' c')) := by
  simp only [add_comm, show ∀ a b c, add a (add b c) = add b (add a c) by intro a b c; rw [← add_assoc, add_comm a b, add_assoc]]

theorem QuadCoeffs.plus_at (p q : QuadCoeffs) (x : K) :
    (p.plus q).at x = add (p.at x) (q.at x) := by
  unfold QuadCoeffs.plus QuadCoeffs.at
  simp only [add_mul]
  exact combine _ _ _ _ _ _

section Vertex
variable {V : Type} [DecidableEq V]

def edgeWeight (d a b : K) : K :=
  add (mul a b) (add (mul d (square a)) (mul d (square b)))

def vertexUpdate (v : V) (x : K) (u : V → K) (w : V) : K :=
  if w = v then x else u w

def vertexEdge (v : V) (d : K) (u : V → K) (e : Edge V) : QuadCoeffs :=
  if e.1 = v then
    if e.2 = v then ⟨0, 0, 1⟩ else ⟨mul d (square (u e.2)), u e.2, d⟩
  else
    if e.2 = v then ⟨mul d (square (u e.1)), u e.1, d⟩
    else ⟨edgeWeight d (u e.1) (u e.2), 0, 0⟩

private theorem edge_left (d x y : K) :
    (QuadCoeffs.mk (mul d (square y)) y d).at x = edgeWeight d x y := by
  revert d x y; decide +kernel
private theorem edge_right (d x y : K) :
    (QuadCoeffs.mk (mul d (square y)) y d).at x = edgeWeight d y x := by
  revert d x y; decide +kernel
private theorem edge_loop (d x : K) :
    (QuadCoeffs.mk 0 0 1).at x = edgeWeight d x x := by
  revert d x; decide +kernel
private theorem edge_const (d x y z : K) :
    (QuadCoeffs.mk (edgeWeight d x y) 0 0).at z = edgeWeight d x y := by
  revert d x y z; decide +kernel

theorem vertexEdge_at (v : V) (d x : K) (u : V → K) (e : Edge V) :
    (vertexEdge v d u e).at x =
      edgeWeight d (vertexUpdate v x u e.1) (vertexUpdate v x u e.2) := by
  by_cases a : e.1 = v <;> by_cases b : e.2 = v
  · simpa only [vertexEdge, vertexUpdate, a, b, if_true] using edge_loop d x
  · simpa only [vertexEdge, vertexUpdate, a, b, if_true, if_false] using edge_left d x (u e.2)
  · simpa only [vertexEdge, vertexUpdate, a, b, if_true, if_false] using edge_right d x (u e.1)
  · simpa only [vertexEdge, vertexUpdate, a, b, if_false] using edge_const d (u e.1) (u e.2) x

def vertexCoeffs (v : V) (d : K) (u : V → K) (es : List (Edge V)) : QuadCoeffs :=
  es.foldr (fun e p => p.plus (vertexEdge v d u e)) .zero

def weightedGraph (d : K) (u : V → K) (es : List (Edge V)) : K :=
  es.foldr (fun e acc => add acc (edgeWeight d (u e.1) (u e.2))) 0

/-- An arbitrary graph, viewed as a polynomial of degree at most two in one label. -/
theorem vertexCoeffs_at (v : V) (d x : K) (u : V → K) (es : List (Edge V)) :
    (vertexCoeffs v d u es).at x = weightedGraph d (vertexUpdate v x u) es := by
  induction es with
  | nil => exact QuadCoeffs.zero_at x
  | cons edge rest ih =>
    change ((vertexCoeffs v d u rest).plus (vertexEdge v d u edge)).at x = _
    rw [QuadCoeffs.plus_at, ih, vertexEdge_at]
    rfl

def meets (v : V) (e : Edge V) : Bool := decide (e.1 = v ∨ e.2 = v)

theorem vertexEdge_quadratic (v : V) (d : K) (u : V → K) (e : Edge V) (h : e.1 ≠ e.2) :
    (vertexEdge v d u e).quadratic = if meets v e then d else 0 := by
  by_cases a : e.1 = v <;> by_cases b : e.2 = v
  · exact (h (a.trans b.symm)).elim
  · simp [vertexEdge, meets, a, b]
  · simp [vertexEdge, meets, a, b]
  · simp [vertexEdge, meets, a, b]

/-- At each loopless vertex, the quadratic coefficient is exactly its degree parity times d. -/
theorem vertexCoeffs_quadratic (v : V) (d : K) (u : V → K) (es : List (Edge V))
    (h : ∀ e ∈ es, e.1 ≠ e.2) :
    (vertexCoeffs v d u es).quadratic = if es.countP (meets v) % 2 = 1 then d else 0 := by
  induction es with
  | nil => rfl
  | cons edge rest ih =>
    have hrest : ∀ e ∈ rest, e.1 ≠ e.2 := fun e he => h e (List.mem_cons_of_mem _ he)
    have he := vertexEdge_quadratic v d u edge (h edge (by simp))
    change add (vertexCoeffs v d u rest).quadratic (vertexEdge v d u edge).quadratic = _
    rw [ih hrest, he]
    cases hm : meets v edge
    · simp [hm, add_zero]
    · have hp : rest.countP (meets v) % 2 = 1 ∨ rest.countP (meets v) % 2 = 0 := by omega
      obtain hp | hp := hp
      · have ho : (rest.countP (meets v) + 1) % 2 = 0 := by omega
        simp [hm, hp, ho, add_self]
      · have ho : (rest.countP (meets v) + 1) % 2 = 1 := by omega
        simp [hm, hp, ho, zero_add]

/-- The other endpoints of edges incident with v; multiplicities are retained. -/
def neighbors (v : V) : List (Edge V) → List V
  | [] => []
  | e :: es => if e.1 = v then e.2 :: neighbors v es
               else if e.2 = v then e.1 :: neighbors v es else neighbors v es

theorem neighbors_length (v : V) (es : List (Edge V)) :
    (neighbors v es).length = es.countP (meets v) := by
  induction es with
  | nil => rfl
  | cons edge rest ih =>
    by_cases a : edge.1 = v <;> by_cases b : edge.2 = v <;>
      simp [neighbors, a, b, meets, ih]

/-- At each loopless vertex the linear coefficient is the sum of neighboring labels. -/
theorem vertexCoeffs_linear (v : V) (d : K) (u : V → K) (es : List (Edge V))
    (h : ∀ e ∈ es, e.1 ≠ e.2) :
    (vertexCoeffs v d u es).linear = (neighbors v es).foldr (fun w a => add a (u w)) 0 := by
  induction es with
  | nil => rfl
  | cons edge rest ih =>
    have hrest : ∀ e ∈ rest, e.1 ≠ e.2 := fun e he => h e (List.mem_cons_of_mem _ he)
    have hne := h edge (by simp)
    change add (vertexCoeffs v d u rest).linear (vertexEdge v d u edge).linear = _
    rw [ih hrest]
    by_cases a : edge.1 = v <;> by_cases b : edge.2 = v
    · exact (hne (a.trans b.symm)).elim
    · simp [neighbors, a, b, vertexEdge]
    · simp [neighbors, a, b, vertexEdge]
    · simp [neighbors, a, b, vertexEdge, add_zero]

omit [DecidableEq V] in
theorem graphForm_eq_weighted (k : C) (g : Option C) (u : V → C) (es : List (Edge V)) :
    graphForm k g u es = weightedGraph (square (t k g)) (fun w => z k (u w)) es := rfl
end Vertex

end ViramelisI.Quadratic
