module
public import Std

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

theorem graph_equality_iff {n : Nat} (k : C) (g : Option C) (eps : Bool)
    (es : List (Edge (Fin n))) (hs : SimpleEdges es) (hne : es ≠ []) :
    27 * graphOnes k g eps es = 8 * 3^n ↔ IsC4OrGaugedP3 k g es := by sorry

theorem original_equality_iff {n : Nat} (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (hne : es ≠ []) :
    27 * graphOnes 0 none false es = 8 * 3^n ↔ IsC4 es := by sorry

theorem original_second_lower {n : Nat} (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (hne : es ≠ []) (hc : ¬ IsC4 es) :
    80 * 3^n ≤ 243 * graphOnes 0 none false es := by sorry

theorem original_second_equality_iff {n : Nat} (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (hne : es ≠ []) :
    243 * graphOnes 0 none false es = 80 * 3^n ↔ IsK24 es := by sorry

theorem original_small_second_lower {n : Nat} (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (hne : es ≠ []) (hc : ¬ IsC4 es) (h4 : 4 ≤ n) (h5 : n ≤ 5) :
    3^n ≤ 3 * graphOnes 0 none false es := by sorry

theorem log_admissible_equality_iff {n : Nat} (k : C) (g : Option C) (eps : Bool)
    (w w' : List (Fin n)) (h : differenceGraph w w' ≠ []) :
    27 * logMismatchCount (gauge k g eps) w w' = 8 * 3^n ↔ IsC4OrGaugedP3 k g (differenceGraph w w') := by sorry

theorem log_original_second_iff {n : Nat}
    (w w' : List (Fin n)) (h : differenceGraph w w' ≠ []) :
    243 * logMismatchCount (gauge 0 none false) w w' = 80 * 3^n ↔ IsK24 (differenceGraph w w') := by sorry

theorem log_original_second_lower {n : Nat} (w w' : List (Fin n)) (h : differenceGraph w w' ≠ [])
    (hc : ¬ IsC4 (differenceGraph w w')) :
    80 * 3^n ≤ 243 * logMismatchCount (gauge 0 none false) w w' := by sorry

theorem log_original_small_second_lower {n : Nat} (w w' : List (Fin n)) (h : differenceGraph w w' ≠ [])
    (hc : ¬ IsC4 (differenceGraph w w')) (h4 : 4 ≤ n) (h5 : n ≤ 5) :
    3^n ≤ 3 * logMismatchCount (gauge 0 none false) w w' := by sorry

theorem log_k24_attains {n : Nat} (h : 6 ≤ n) :
    ∃ w w' : List (Fin n), DoubleOccurrence w ∧ DoubleOccurrence w' ∧ differenceGraph w w' ≠ [] ∧
      243 * logMismatchCount (gauge 0 none false) w w' = 80 * 3^n := by sorry

theorem log_one_edge_attains {n : Nat} (h : 2 ≤ n) :
    ∃ w w' : List (Fin n), DoubleOccurrence w ∧ DoubleOccurrence w' ∧ differenceGraph w w' ≠ [] ∧
      ¬ IsC4 (differenceGraph w w') ∧ 3 * logMismatchCount (gauge 0 none false) w w' = 3^n := by sorry

theorem exact_table_count {n : Nat} (h : 4 ≤ n) :
    ∃ ms : List Nat, ms.Nodup ∧ (∀ m ∈ ms, m < 64) ∧
      ms.length = (if n = 4 then 22 else 21) ∧
      ∀ m : Fin 64, (m.val ∈ ms ↔ TableWin m.val n) ∧
        (m.val ∈ ms ↔ LogWin m.val n) := by sorry

end ViramelisI.ClassificationRegistry
