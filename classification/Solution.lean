module
public import FullArticle
set_option linter.unusedSimpArgs false

@[expose] public section
namespace ViramelisI.ClassificationRegistry

abbrev C := Fin 3

abbrev Edge (V : Type) := V × V

abbrev K := Fin 4

def omegaPow (a : C) : K := ⟨a.val + 1, by omega⟩

def mul (x y : K) : K :=
  if x.val = 0 ∨ y.val = 0 then 0
  else omegaPow (⟨(x.val+y.val+1)%3, by omega⟩ : C)

def square (x : K) : K := mul x x

def t (k : C) (g : Option C) : K :=
  match g with
  | none => 0
  | some j => omegaPow (k+k-j)

def gauge (k : C) (g : Option C) (eps : Bool) (x y : C) : Bool :=
  decide (x+y=k) ^^ decide (g = some x) ^^ decide (g = some y) ^^ eps

def graphSignal {V : Type} (k : C) (g : Option C) (eps : Bool)
    (u : V → C) (es : List (Edge V)) : Bool :=
  es.foldr (fun e acc => acc ^^ gauge k g eps (u e.1) (u e.2)) false

def roleMass : (n : Nat) → ((Fin n → C) → Nat) → Nat
  | 0, f => f (fun i => Fin.elim0 i)
  | n+1, f => roleMass n (fun u => f (Fin.cases 0 u)) +
    roleMass n (fun u => f (Fin.cases 1 u)) + roleMass n (fun u => f (Fin.cases 2 u))

def graphOnes {n : Nat} (k : C) (g : Option C) (eps : Bool)
    (es : List (Edge (Fin n))) : Nat :=
  roleMass n (fun u => (graphSignal k g eps u es).toNat)

def neighbors {V : Type} [DecidableEq V] (v : V) : List (Edge V) → List V
  | [] => []
  | e :: es => if e.1 = v then e.2 :: neighbors v es
               else if e.2 = v then e.1 :: neighbors v es else neighbors v es

def between {V : Type} [DecidableEq V] (v w : V) (e : Edge V) : Bool :=
  decide ((e.1 = v ∧ e.2 = w) ∨ (e.1 = w ∧ e.2 = v))

def edgeCount {V : Type} [DecidableEq V] (v w : V) (es : List (Edge V)) : Nat := es.countP (between v w)

def IsTwoCenter {V : Type} [DecidableEq V] (i j : V) (es : List (Edge V)) : Prop :=
  edgeCount i j es = 0 ∧
  (∀ a b, a ≠ b → a ≠ i → a ≠ j → b ≠ i → b ≠ j → edgeCount a b es = 0) ∧
  (∀ a, a ≠ i → a ≠ j → edgeCount i a es = edgeCount j a es)

def SimpleEdges {V : Type} [DecidableEq V] (es : List (Edge V)) : Prop :=
  (∀ e ∈ es, e.1 ≠ e.2) ∧ (∀ a b, a ≠ b → edgeCount a b es ≤ 1)

def IsC4OrGaugedP3 {n : Nat} (k : C) (g : Option C) (es : List (Edge (Fin n))) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ IsTwoCenter i j es ∧
    ((neighbors i es).length = 2 ∨ ((neighbors i es).length = 1 ∧ square (t k g) ≠ 0))

def IsC4 {n : Nat} (es : List (Edge (Fin n))) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ IsTwoCenter i j es ∧ (neighbors i es).length = 2

def IsK24 {n : Nat} (es : List (Edge (Fin n))) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ IsTwoCenter i j es ∧ (neighbors i es).length = 4

def entry (m x y : Nat) : Bool :=
  let a := min x y
  let b := max x y
  m.testBit (if a = 0 then b else if a = 1 then 2+b else 5)

def tableSignal {V : Type} (F : C → C → Bool) (u : V → C) (es : List (Edge V)) : Bool :=
  es.foldr (fun e b => b ^^ F (u e.1) (u e.2)) false

def tableOnes {n : Nat} (F : C → C → Bool) (es : List (Edge (Fin n))) : Nat :=
  roleMass n (fun u => (tableSignal F u es).toNat)

def maskTable (m : Nat) (x y : C) : Bool := entry m x.val y.val

def maskOnes {n : Nat} (m : Nat) (es : List (Edge (Fin n))) : Nat := tableOnes (maskTable m) es

def TableWin (m n : Nat) : Prop :=
  ∀ es : List (Edge (Fin n)), SimpleEdges es → es ≠ [] → 8 * 3^n ≤ 27 * maskOnes m es

def dedupList {V : Type} [DecidableEq V] : List V → List V
  | [] => []
  | v::l => if v ∈ l then dedupList l else v :: dedupList l

def vertexUniverse (n : Nat) : List (Fin n) := List.ofFn id

def edgeUniverse (n : Nat) : List (Edge (Fin n)) :=
  dedupList ((vertexUniverse n).flatMap fun a =>
    ((vertexUniverse n).map fun b => (a,b)).filter (fun e => decide (e.1 < e.2)))

def DoubleOccurrence {n : Nat} (w : List (Fin n)) : Prop := ∀ v, w.count v = 2

def interlaces {n : Nat} (w : List (Fin n)) (e : Edge (Fin n)) : Bool :=
  let ab := w.filter (fun v => v == e.1 || v == e.2)
  decide (ab = [e.1,e.2,e.1,e.2] ∨ ab = [e.2,e.1,e.2,e.1])

def logGraph {n : Nat} (w : List (Fin n)) : List (Edge (Fin n)) :=
  (edgeUniverse n).filter (interlaces w)

def differenceGraph {n : Nat} (w w' : List (Fin n)) : List (Edge (Fin n)) :=
  (edgeUniverse n).filter (fun e => interlaces w e ^^ interlaces w' e)

def logFingerprint {n : Nat} (F : C → C → Bool) (w : List (Fin n)) (u : Fin n → C) : Bool :=
  tableSignal F u (logGraph w)

def logMismatchCount {n : Nat} (F : C → C → Bool) (w w' : List (Fin n)) : Nat :=
  roleMass n (fun u => (logFingerprint F w u ^^ logFingerprint F w' u).toNat)

def LogWin (m n : Nat) : Prop :=
  ∀ w w' : List (Fin n), DoubleOccurrence w → DoubleOccurrence w' → differenceGraph w w' ≠ [] →
    8 * 3^n ≤ 27 * logMismatchCount (maskTable m) w w'

private theorem roleMass_eq (n : Nat) (f : (Fin n → C) → Nat) :
    roleMass n f = Quadratic.roleMass n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [roleMass, Quadratic.roleMass, ih]

private theorem neighbors_eq {V : Type} [DecidableEq V] (v : V) (es : List (Edge V)) :
    neighbors v es = Quadratic.neighbors v es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [neighbors, Quadratic.neighbors, ih]

private theorem dedup_eq {V : Type} [DecidableEq V] (es : List V) :
    dedupList es = Quadratic.dedupList es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [dedupList, Quadratic.dedupList, ih]

private theorem diff_eq {n : Nat} (w w' : List (Fin n)) :
    differenceGraph w w' = Quadratic.differenceGraph w w' := by
  unfold differenceGraph edgeUniverse
  rw [dedup_eq]
  rfl

private theorem fingerprint_eq {n : Nat} (F : C → C → Bool) (w : List (Fin n)) (u : Fin n → C) :
    logFingerprint F w u = Quadratic.logFingerprint F w u := by
  unfold logFingerprint logGraph edgeUniverse
  rw [dedup_eq]
  rfl

private theorem log_eq {n : Nat} (F : C → C → Bool) (w w' : List (Fin n)) :
    logMismatchCount F w w' = Quadratic.logMismatchCount F w w' := by
  unfold logMismatchCount
  simp only [roleMass_eq, fingerprint_eq, Quadratic.logMismatchCount]

private theorem ones_eq {n : Nat} (k : C) (g : Option C) (e : Bool) (es : List (Edge (Fin n))) :
    graphOnes k g e es = Quadratic.graphOnes k g e es := by
  unfold graphOnes
  rw [roleMass_eq]
  rfl

private theorem c4_eq {n : Nat} (es : List (Edge (Fin n))) : IsC4 es = Quadratic.IsC4 es := by
  unfold IsC4 Quadratic.IsC4
  simp only [neighbors_eq]
  rfl

private theorem k24_eq {n : Nat} (es : List (Edge (Fin n))) : IsK24 es = Quadratic.IsK24 es := by
  unfold IsK24 Quadratic.IsK24
  simp only [neighbors_eq]
  rfl

private theorem extrema_eq {n : Nat} (k : C) (g : Option C) (es : List (Edge (Fin n))) :
    IsC4OrGaugedP3 k g es = Quadratic.IsC4OrGaugedP3 k g es := by
  unfold IsC4OrGaugedP3 Quadratic.IsC4OrGaugedP3
  simp only [neighbors_eq]
  rfl

private theorem tablewin_eq (m n : Nat) : TableWin m n = Quadratic.TableWin m n := by
  unfold TableWin maskOnes tableOnes
  simp only [roleMass_eq]
  rfl

private theorem logwin_eq (m n : Nat) : LogWin m n = Quadratic.LogWin m n := by
  unfold LogWin
  simp only [diff_eq, log_eq]
  rfl

theorem graph_equality_iff {n : Nat} (k : C) (g : Option C) (eps : Bool)
    (es : List (Edge (Fin n))) (hs : SimpleEdges es) (hne : es ≠ []) :
    27 * graphOnes k g eps es = 8 * 3^n ↔ IsC4OrGaugedP3 k g es := by
  simp only [ones_eq, extrema_eq, c4_eq, k24_eq, diff_eq, log_eq] at *
  exact ViramelisI.Quadratic.graph_equality_iff k g eps es hs hne

theorem original_equality_iff {n : Nat} (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (hne : es ≠ []) :
    27 * graphOnes 0 none false es = 8 * 3^n ↔ IsC4 es := by
  simp only [ones_eq, extrema_eq, c4_eq, k24_eq, diff_eq, log_eq] at *
  exact ViramelisI.Quadratic.original_equality_iff es hs hne

theorem original_second_lower {n : Nat} (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (hne : es ≠ []) (hc : ¬ IsC4 es) :
    80 * 3^n ≤ 243 * graphOnes 0 none false es := by
  simp only [ones_eq, extrema_eq, c4_eq, k24_eq, diff_eq, log_eq] at *
  exact ViramelisI.Quadratic.original_second_lower es hs hne hc

theorem original_second_equality_iff {n : Nat} (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (hne : es ≠ []) :
    243 * graphOnes 0 none false es = 80 * 3^n ↔ IsK24 es := by
  simp only [ones_eq, extrema_eq, c4_eq, k24_eq, diff_eq, log_eq] at *
  exact ViramelisI.Quadratic.original_second_equality_iff es hs hne

theorem original_small_second_lower {n : Nat} (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (hne : es ≠ []) (hc : ¬ IsC4 es) (h4 : 4 ≤ n) (h5 : n ≤ 5) :
    3^n ≤ 3 * graphOnes 0 none false es := by
  simp only [ones_eq, extrema_eq, c4_eq, k24_eq, diff_eq, log_eq] at *
  exact ViramelisI.Quadratic.original_small_second_lower es hs hne hc h4 h5

theorem log_admissible_equality_iff {n : Nat} (k : C) (g : Option C) (eps : Bool)
    (w w' : List (Fin n)) (h : differenceGraph w w' ≠ []) :
    27 * logMismatchCount (gauge k g eps) w w' = 8 * 3^n ↔ IsC4OrGaugedP3 k g (differenceGraph w w') := by
  simp only [ones_eq, extrema_eq, c4_eq, k24_eq, diff_eq, log_eq] at *
  exact ViramelisI.Quadratic.log_admissible_equality_iff k g eps w w' h

theorem log_original_second_iff {n : Nat}
    (w w' : List (Fin n)) (h : differenceGraph w w' ≠ []) :
    243 * logMismatchCount (gauge 0 none false) w w' = 80 * 3^n ↔ IsK24 (differenceGraph w w') := by
  simp only [ones_eq, extrema_eq, c4_eq, k24_eq, diff_eq, log_eq] at *
  exact ViramelisI.Quadratic.log_original_second_iff w w' h

theorem log_original_second_lower {n : Nat} (w w' : List (Fin n)) (h : differenceGraph w w' ≠ [])
    (hc : ¬ IsC4 (differenceGraph w w')) :
    80 * 3^n ≤ 243 * logMismatchCount (gauge 0 none false) w w' := by
  simp only [ones_eq, extrema_eq, c4_eq, k24_eq, diff_eq, log_eq] at *
  exact ViramelisI.Quadratic.log_original_second_lower w w' h hc

theorem log_original_small_second_lower {n : Nat} (w w' : List (Fin n)) (h : differenceGraph w w' ≠ [])
    (hc : ¬ IsC4 (differenceGraph w w')) (h4 : 4 ≤ n) (h5 : n ≤ 5) :
    3^n ≤ 3 * logMismatchCount (gauge 0 none false) w w' := by
  simp only [ones_eq, extrema_eq, c4_eq, k24_eq, diff_eq, log_eq] at *
  exact ViramelisI.Quadratic.log_original_small_second_lower w w' h hc h4 h5

theorem log_k24_attains {n : Nat} (h : 6 ≤ n) :
    ∃ w w' : List (Fin n), DoubleOccurrence w ∧ DoubleOccurrence w' ∧ differenceGraph w w' ≠ [] ∧
      243 * logMismatchCount (gauge 0 none false) w w' = 80 * 3^n := by
  simp only [ones_eq, extrema_eq, c4_eq, k24_eq, diff_eq, log_eq] at *
  exact ViramelisI.Quadratic.log_k24_attains h

theorem log_one_edge_attains {n : Nat} (h : 2 ≤ n) :
    ∃ w w' : List (Fin n), DoubleOccurrence w ∧ DoubleOccurrence w' ∧ differenceGraph w w' ≠ [] ∧
      ¬ IsC4 (differenceGraph w w') ∧ 3 * logMismatchCount (gauge 0 none false) w w' = 3^n := by
  simp only [ones_eq, extrema_eq, c4_eq, k24_eq, diff_eq, log_eq] at *
  exact ViramelisI.Quadratic.log_one_edge_attains h

theorem exact_table_count {n : Nat} (h : 4 ≤ n) :
    ∃ ms : List Nat, ms.Nodup ∧ (∀ m ∈ ms, m < 64) ∧
      ms.length = (if n = 4 then 22 else 21) ∧
      ∀ m : Fin 64, (m.val ∈ ms ↔ TableWin m.val n) ∧
        (m.val ∈ ms ↔ LogWin m.val n) := by
  open ViramelisI in
  open ViramelisI.Quadratic in
  refine ⟨winningMasks n, ?_, ?_, winningMasks_count h, fun m => ⟨?_, ?_⟩⟩
  · by_cases hn : n = 4 <;>
      simp only [winningMasks, hn, if_true, if_false, Classification.fourWitnessSurvivors,
        Classification.witnessSurvivors] <;> exact List.Pairwise.filter _ List.nodup_range
  · intro m hm
    by_cases hn : n = 4 <;>
      simp only [winningMasks, hn, if_true, if_false, Classification.fourWitnessSurvivors,
        Classification.witnessSurvivors] at hm <;>
      exact List.mem_range.mp (List.mem_filter.mp hm).1
  · rw [tablewin_eq]; exact winningMasks_iff h m
  · rw [logwin_eq]; exact winningMasks_log_iff h m

end ViramelisI.ClassificationRegistry
