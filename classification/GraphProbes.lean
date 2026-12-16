module
public import QuadraticFibers

@[expose] public section
namespace ViramelisI.Quadratic

section
variable {V : Type} [DecidableEq V]

theorem weightedGraph_vanishes_of_coverage (d : K) (es : List (Edge V))
    (h : ∀ u : V → K, (∀ v, u v ≠ 0) → weightedGraph d u es = 0)
    (vs : List V) (u : V → K) (hu : ∀ v, v ∉ vs → u v ≠ 0) :
    weightedGraph d u es = 0 := by
  induction vs generalizing u with
  | nil => exact h u (fun v => hu v (by simp))
  | cons v rest ih =>
    have hz (x : K) (hx : x ∈ nonzeroLabels) :
        weightedGraph d (vertexUpdate v x u) es = 0 := by
      apply ih
      intro w hw
      by_cases hwv : w = v
      · have hh : ∀ y : K, y ∈ nonzeroLabels → y ≠ 0 := by decide +kernel
        simpa [vertexUpdate, hwv] using hh x hx
      · simpa [vertexUpdate, hwv] using hu w (by simp [hwv, hw])
    obtain ⟨hc, hl, hq⟩ := (graph_fiber_vanishes_iff v d u es).mp hz
    have hu' : vertexUpdate v (u v) u = u := by
      funext w
      by_cases h : w = v <;> simp [vertexUpdate, h]
    have hh := vertexCoeffs_at v d (u v) u es
    rw [hu'] at hh
    rw [← hh]
    change add (vertexCoeffs v d u es).constant
      (add (mul (vertexCoeffs v d u es).linear (u v))
           (mul (vertexCoeffs v d u es).quadratic (square (u v)))) = 0
    rw [hc, hl, hq]
    exact QuadCoeffs.zero_at _

def foldField (l : List V) (f : V → K) : K := l.foldr (fun a s => add s (f a)) 0

def onOne (v : V) (x : V) : K := if x = v then 1 else 0
def onPair (v w : V) (x : V) : K := if x = v ∨ x = w then 1 else 0

def between (v w : V) (e : Edge V) : Bool :=
  decide ((e.1 = v ∧ e.2 = w) ∨ (e.1 = w ∧ e.2 = v))

def isLoopAt (v : V) (e : Edge V) : Bool := decide (e.1 = v ∧ e.2 = v)
def isCutAt (v : V) (e : Edge V) : Bool := decide (e.1 = v) ^^ decide (e.2 = v)

def parityScalar (a : K) (r : Nat) : K := if r % 2 = 1 then a else 0

theorem parityScalar_succ (a : K) (r : Nat) :
    parityScalar a (r+1) = add (parityScalar a r) a := by
  by_cases h : r%2 = 1
  · have hh : (r+1)%2 = 0 := by omega
    simp [parityScalar, h, hh, add_self]
  · have hh : (r+1)%2 = 1 := by omega
    simp [parityScalar, h, hh, zero_add]

theorem field_add_interchange (a b c d : K) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  revert a b c d; decide +kernel

omit [DecidableEq V] in
theorem weightedGraph_of_map {W : Type} (f : V → W) (d : K) (u : W → K) (es : List (Edge V)) :
    weightedGraph d u (es.map (fun e => (f e.1, f e.2))) = weightedGraph d (u ∘ f) es := by
  induction es with
  | nil => rfl
  | cons a rest ih =>
    change add (weightedGraph d u (rest.map _)) _ = add (weightedGraph d (u ∘ f) rest) _
    rw [ih]
    rfl

omit [DecidableEq V] in
theorem weightedGraph_fold (d : K) (u : V → K) (es : List (Edge V)) :
    weightedGraph d u es = foldField es (fun e => edgeWeight d (u e.1) (u e.2)) := rfl

theorem foldField_add {W : Type} (l : List W) (a b : W → K) :
    foldField l (fun x => add (a x) (b x)) = add (foldField l a) (foldField l b) := by
  induction l with
  | nil => exact (zero_add 0).symm
  | cons e rest ih =>
    change add (foldField rest (fun x => add (a x) (b x))) (add (a e) (b e)) =
      add (add (foldField rest a) (a e)) (add (foldField rest b) (b e))
    rw [ih, field_add_interchange]

theorem foldField_parity {W : Type} (l : List W) (b : W → Bool) (a : K) :
    foldField l (fun e => if b e then a else 0) = parityScalar a (l.countP b) := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    change add (foldField rest (fun e => if b e then a else 0)) (if b e then a else 0) = _
    rw [ih]
    cases hb : b e
    · simp [hb, add_zero]
    · simp [hb, parityScalar_succ]

private theorem weighted_one_edge (d : K) (x y : Bool) :
    edgeWeight d (if x then 1 else 0) (if y then 1 else 0) =
      add (if x && y then 1 else 0) (if x ^^ y then d else 0) := by
  revert d x y; decide +kernel

theorem singleton_coefficient (d : K) (v : V) (es : List (Edge V)) :
    weightedGraph d (onOne v) es =
      add (parityScalar 1 (es.countP (isLoopAt v))) (parityScalar d (es.countP (isCutAt v))) := by
  rw [weightedGraph_fold, ← foldField_parity, ← foldField_parity, ← foldField_add]
  congr 1
  funext e
  have hh := weighted_one_edge d (decide (e.1 = v)) (decide (e.2 = v))
  simpa [onOne, isLoopAt, isCutAt, Bool.decide_and] using hh

private theorem weighted_pair_edge (d : K) (a b c e : Bool) (h1 : !(a && b) = true)
    (h2 : !(c && e) = true) :
    add (edgeWeight d (if a || b then 1 else 0) (if c || e then 1 else 0))
      (add (edgeWeight d (if a then 1 else 0) (if c then 1 else 0))
           (edgeWeight d (if b then 1 else 0) (if e then 1 else 0))) =
      if a && e || b && c then 1 else 0 := by
  revert d a b c e; decide +kernel

theorem mixed_coefficient (d : K) (v w : V) (hv : v ≠ w) (es : List (Edge V)) :
    add (weightedGraph d (onPair v w) es)
      (add (weightedGraph d (onOne v) es) (weightedGraph d (onOne w) es)) =
    parityScalar 1 (es.countP (between v w)) := by
  simp only [weightedGraph_fold]
  rw [← foldField_add, ← foldField_add, ← foldField_parity]
  congr 1
  funext e
  have hn (a : V) : !(decide (a = v) && decide (a = w)) = true := by
    by_cases h : a = v
    · subst a
      simp [hv]
    · simp [h]
  simpa [onPair, onOne, between, Bool.decide_or, Bool.decide_and] using
    weighted_pair_edge d (decide (e.1 = v)) (decide (e.1 = w))
      (decide (e.2 = v)) (decide (e.2 = w)) (hn e.1) (hn e.2)

theorem mixed_even_if_zero (d : K) (v w : V) (hv : v ≠ w)
    (es : List (Edge V)) (hz : ∀ u : V → K, weightedGraph d u es = 0) :
    (es.countP (between v w)) % 2 = 0 := by
  have h := mixed_coefficient d v w hv es
  rw [hz, hz, hz] at h
  unfold parityScalar at h
  split at h
  · simp [zero_add] at h
  · omega

end

end ViramelisI.Quadratic
