module
public import VertexDecomposition

@[expose] public section
namespace ViramelisI.Quadratic

/-- Sum over every vector of independent uniform roles, unnormalized. -/
def roleMass : (n : Nat) → ((Fin n → C) → Nat) → Nat
  | 0, f => f (fun i => Fin.elim0 i)
  | n+1, f => roleMass n (fun u => f (Fin.cases 0 u)) +
    roleMass n (fun u => f (Fin.cases 1 u)) + roleMass n (fun u => f (Fin.cases 2 u))

theorem roleMass_congr (n : Nat) {f g : (Fin n → C) → Nat}
    (h : ∀ u, f u = g u) : roleMass n f = roleMass n g :=
  congrArg (roleMass n) (funext h)

theorem roleMass_le (n : Nat) (f g : (Fin n → C) → Nat) (h : ∀ u, f u ≤ g u) :
    roleMass n f ≤ roleMass n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [roleMass]
    have h0 := ih (fun u => f (Fin.cases 0 u)) (fun u => g (Fin.cases 0 u)) (fun _ => h _)
    have h1 := ih (fun u => f (Fin.cases 1 u)) (fun u => g (Fin.cases 1 u)) (fun _ => h _)
    have h2 := ih (fun u => f (Fin.cases 2 u)) (fun u => g (Fin.cases 2 u)) (fun _ => h _)
    omega

theorem roleMass_add (n : Nat) (f g : (Fin n → C) → Nat) :
    roleMass n (fun u => f u + g u) = roleMass n f + roleMass n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [roleMass]
    rw [ih (fun u => f (Fin.cases 0 u)), ih (fun u => f (Fin.cases 1 u)), ih (fun u => f (Fin.cases 2 u))]
    omega

theorem roleMass_mul (n a : Nat) (f : (Fin n → C) → Nat) :
    roleMass n (fun u => a * f u) = a * roleMass n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [roleMass, Nat.mul_add]; rw [ih, ih, ih]

theorem roleMass_one (n : Nat) : roleMass n (fun _ => 1) = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [roleMass, ih, Nat.pow_succ]; omega

def roleShift {n : Nat} (c : C) (u : Fin n → C) : Fin n → C := fun v => u v + c

private theorem roleShift_cons {n : Nat} (c x : C) (u : Fin n → C) :
    roleShift c (Fin.cases x u) = Fin.cases (x+c) (roleShift c u) := by
  funext j
  refine Fin.cases ?_ (fun _ => ?_) j <;> simp [roleShift]

/-- Joint rotation of every role is a bijection of the product sample space. -/
theorem roleMass_shift (n : Nat) (c : C) (f : (Fin n → C) → Nat) :
    roleMass n (fun u => f (roleShift c u)) = roleMass n f := by
  induction n with
  | zero =>
    apply congrArg f
    funext j
    exact Fin.elim0 j
  | succ n ih =>
    simp only [roleMass, roleShift_cons]
    rw [ih (fun u => f (Fin.cases (0+c) u)), ih (fun u => f (Fin.cases (1+c) u)),
      ih (fun u => f (Fin.cases (2+c) u))]
    have hc : ∀ j : C, j = 0 ∨ j = 1 ∨ j = 2 := by decide +kernel
    rcases hc c with rfl | rfl | rfl
    · simp
    · rw [show (0+1 : C)=1 by decide, show (1+1 : C)=2 by decide, show (2+1 : C)=0 by decide]
      omega
    · rw [show (0+2 : C)=2 by decide, show (1+2 : C)=0 by decide, show (2+2 : C)=1 by decide]
      omega

private theorem edge_scale (d c x y : K) :
    edgeWeight d (mul c x) (mul c y) = mul (square c) (edgeWeight d x y) := by
  revert d c x y; decide +kernel

theorem weightedGraph_scale {V : Type} (d c : K) (u : V → K) (es : List (Edge V)) :
    weightedGraph d (fun v => mul c (u v)) es = mul (square c) (weightedGraph d u es) := by
  induction es with
  | nil =>
    change 0 = mul (square c) 0
    revert c; decide +kernel
  | cons edge rest ih =>
    change add (weightedGraph d (fun v => mul c (u v)) rest)
      (edgeWeight d (mul c (u edge.1)) (mul c (u edge.2))) =
      mul (square c) (add (weightedGraph d u rest) (edgeWeight d (u edge.1) (u edge.2)))
    rw [ih, edge_scale, mul_add]

private theorem z_shift (k x c : C) : z k (x+c) = mul (omegaPow c) (z k x) := by
  revert k x c; decide +kernel

theorem graphForm_shift {n : Nat} (k : C) (g : Option C)
    (u : Fin n → C) (es : List (Edge (Fin n))) (c : C) :
    graphForm k g (roleShift c u) es = mul (square (omegaPow c)) (graphForm k g u es) := by
  repeat rw [graphForm_eq_weighted]
  simpa only [roleShift, z_shift] using
    weightedGraph_scale (square (t k g)) (omegaPow c) (fun v => z k (u v)) es

private theorem trace_orbit (x : K) :
    (trace (mul (square (omegaPow 0)) x)).toNat +
      (trace (mul (square (omegaPow 1)) x)).toNat +
      (trace (mul (square (omegaPow 2)) x)).toNat =
    2 * (x != 0).toNat := by revert x; decide +kernel

def graphNonzeroCount {n : Nat} (k : C) (g : Option C) (es : List (Edge (Fin n))) : Nat :=
  roleMass n (fun u => (graphForm k g u es != 0).toNat)

def graphTraceCount {n : Nat} (k : C) (g : Option C) (es : List (Edge (Fin n))) : Nat :=
  roleMass n (fun u => (trace (graphForm k g u es)).toNat)

theorem graphTraceCount_exact {n : Nat} (k : C) (g : Option C) (es : List (Edge (Fin n))) :
    3 * graphTraceCount k g es = 2 * graphNonzeroCount k g es := by
  let f (u : Fin n → C) := (trace (graphForm k g u es)).toNat
  let F (c : C) (u : Fin n → C) := f (roleShift c u)
  have h (u : Fin n → C) : F 0 u + F 1 u + F 2 u = 2 * (graphForm k g u es != 0).toNat := by
    simpa only [F, f, graphForm_shift] using trace_orbit (graphForm k g u es)
  have hm := roleMass_congr n h
  rw [roleMass_add, roleMass_add, roleMass_mul] at hm
  change roleMass n (fun u => f (roleShift 0 u)) + roleMass n (fun u => f (roleShift 1 u)) +
    roleMass n (fun u => f (roleShift 2 u)) = 2 * graphNonzeroCount k g es at hm
  rw [roleMass_shift, roleMass_shift, roleMass_shift] at hm
  change 3 * roleMass n f = _
  omega

def graphOnes {n : Nat} (k : C) (g : Option C) (eps : Bool)
    (es : List (Edge (Fin n))) : Nat :=
  roleMass n (fun u => (graphSignal k g eps u es).toNat)

/-- Exact transfer of the quadratic weight to observed bit probability. -/
theorem graphOnes_exact {n : Nat} (k : C) (g : Option C) (eps : Bool)
    (es : List (Edge (Fin n))) :
    if constantTerm eps es.length then
      3 * graphOnes k g eps es + 2 * graphNonzeroCount k g es = 3 * 3^n
    else 3 * graphOnes k g eps es = 2 * graphNonzeroCount k g es := by
  have ht := graphTraceCount_exact k g es
  cases h : constantTerm eps es.length
  · have eq : graphOnes k g eps es = graphTraceCount k g es := by
      apply roleMass_congr
      intro u
      rw [graph_signal_trace, h]
      cases trace (graphForm k g u es) <;> decide
    simpa [eq] using ht
  · have ph (u : Fin n → C) :
        (graphSignal k g eps u es).toNat + (trace (graphForm k g u es)).toNat = 1 := by
      rw [graph_signal_trace, h]
      cases trace (graphForm k g u es) <;> decide
    have hp := roleMass_congr n ph
    rw [roleMass_add, roleMass_one] at hp
    change graphOnes k g eps es + graphTraceCount k g es = 3^n at hp
    simp only [if_true]
    omega

end ViramelisI.Quadratic
