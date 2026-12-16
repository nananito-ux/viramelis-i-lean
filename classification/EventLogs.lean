module
public import TableExclusion

@[expose] public section
namespace ViramelisI.Quadratic

def dedupList {V : Type} [DecidableEq V] : List V → List V
  | [] => []
  | v::l => if v ∈ l then dedupList l else v :: dedupList l

theorem mem_dedupList {V : Type} [DecidableEq V] (v : V) (l : List V) :
    v ∈ dedupList l ↔ v ∈ l := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a ∈ xs
    · simp [dedupList, h, ih]
      exact fun he => he ▸ h
    · simp [dedupList, h, ih]

theorem dedupList_nodup {V : Type} [DecidableEq V] (l : List V) :
    (dedupList l).Nodup := by
  induction l with
  | nil => simp [dedupList]
  | cons a xs ih =>
    by_cases h : a ∈ xs <;> simp [dedupList, h, ih, mem_dedupList]

def vertexUniverse (n : Nat) : List (Fin n) := List.ofFn id

def edgeUniverse (n : Nat) : List (Edge (Fin n)) :=
  dedupList ((vertexUniverse n).flatMap fun a =>
    ((vertexUniverse n).map fun b => (a,b)).filter (fun e => decide (e.1 < e.2)))

theorem mem_vertexUniverse {n : Nat} (v : Fin n) : v ∈ vertexUniverse n :=
  List.mem_ofFn.mpr ⟨v,rfl⟩

theorem mem_edgeUniverse {n : Nat} (a b : Fin n) : (a,b) ∈ edgeUniverse n ↔ a < b := by
  unfold edgeUniverse
  rw [mem_dedupList, List.mem_flatMap]
  constructor
  · intro ⟨x,hx,he⟩
    exact decide_eq_true_eq.mp (List.mem_filter.mp he).2
  · intro h
    exact ⟨a,mem_vertexUniverse a,List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨b,mem_vertexUniverse b,rfl⟩,decide_eq_true h⟩⟩

theorem simple_of_ordered_nodup {n : Nat} (es : List (Edge (Fin n))) (hn : es.Nodup)
    (ho : ∀ e ∈ es, e.1 < e.2) : SimpleEdges es := by
  refine ⟨fun e he => Fin.ne_of_lt (ho e he),?_⟩
  have hh (a b : Fin n) (hab : a < b) : edgeCount a b es ≤ 1 := by
    have hC : edgeCount a b es = es.count (a,b) := by
      unfold edgeCount
      rw [List.count_eq_countP]
      apply List.countP_congr
      intro e he
      simp only [between, decide_eq_true_eq, beq_iff_eq, Prod.ext_iff]
      constructor
      · rintro (hc | ⟨h1,h2⟩)
        · exact hc
        · have hz := ho e he
          rw [h1,h2] at hz
          omega
      · exact Or.inl
    rw [hC]
    exact (List.nodup_iff_count.mp hn) _
  intro a b hab
  by_cases h : a < b
  · exact hh a b h
  · rw [edgeCount_symm]
    exact hh b a (by omega)

theorem edgeUniverse_simple (n : Nat) : SimpleEdges (edgeUniverse n) := by
  apply simple_of_ordered_nodup
  · exact dedupList_nodup _
  · rintro ⟨a,b⟩ h
    exact (mem_edgeUniverse a b).mp h

theorem simple_filter {n : Nat} (es : List (Edge (Fin n))) (p : Edge (Fin n) → Bool)
    (h : SimpleEdges es) : SimpleEdges (es.filter p) := by
  refine ⟨fun e he => h.1 e (List.mem_filter.mp he).1,?_⟩
  intro a b hab
  have hl := h.2 a b hab
  have hc (l : List (Edge (Fin n))) : (l.filter p).countP (between a b) ≤ l.countP (between a b) := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons e rest ih =>
      simp only [List.filter_cons, List.countP_cons]
      split
      · simp only [List.countP_cons]; omega
      · omega
  exact Nat.le_trans (hc es) hl

def DoubleOccurrence {n : Nat} (w : List (Fin n)) : Prop := ∀ v, w.count v = 2

/-- An edge is present exactly when the restrictions to two labels alternate. -/
def interlaces {n : Nat} (w : List (Fin n)) (e : Edge (Fin n)) : Bool :=
  let ab := w.filter (fun v => v == e.1 || v == e.2)
  decide (ab = [e.1,e.2,e.1,e.2] ∨ ab = [e.2,e.1,e.2,e.1])

def logGraph {n : Nat} (w : List (Fin n)) : List (Edge (Fin n)) :=
  (edgeUniverse n).filter (interlaces w)

def differenceGraph {n : Nat} (w w' : List (Fin n)) : List (Edge (Fin n)) :=
  (edgeUniverse n).filter (fun e => interlaces w e ^^ interlaces w' e)

theorem differenceGraph_simple {n : Nat} (w w' : List (Fin n)) : SimpleEdges (differenceGraph w w') :=
  simple_filter _ _ (edgeUniverse_simple n)

theorem signal_filter_xor {V : Type} (F : C → C → Bool) (u : V → C) (es : List (Edge V))
    (p q : Edge V → Bool) :
    (tableSignal F u (es.filter p) ^^ tableSignal F u (es.filter q)) =
      tableSignal F u (es.filter (fun e => p e ^^ q e)) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have hb (a b c : Bool) : ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by
      cases a <;> cases b <;> cases c <;> decide
    have hc (a b c : Bool) : ((a ^^ c) ^^ b) = ((a ^^ b) ^^ c) := by
      cases a <;> cases b <;> cases c <;> decide
    simp only [tableSignal] at ih
    cases hp : p e <;> cases hq : q e <;> simp only [List.filter_cons,hp,hq,Bool.false_xor,
         Bool.true_xor, Bool.not_false, Bool.not_true, Bool.false_eq_true,if_false,if_true,
         tableSignal, List.foldr_cons]
    · exact ih
    · rw [← Bool.xor_assoc]; rw [ih]
    · rw [hc, ih]
    · rw [hb, ih]

def logFingerprint {n : Nat} (F : C → C → Bool) (w : List (Fin n)) (u : Fin n → C) : Bool :=
  tableSignal F u (logGraph w)

def logMismatchCount {n : Nat} (F : C → C → Bool) (w w' : List (Fin n)) : Nat :=
  roleMass n (fun u => (logFingerprint F w u ^^ logFingerprint F w' u).toNat)

theorem log_mismatch_eq_graph {n : Nat} (F : C → C → Bool) (w w' : List (Fin n)) :
    logMismatchCount F w w' = tableOnes F (differenceGraph w w') := by
  apply roleMass_congr
  intro u
  exact congrArg Bool.toNat (signal_filter_xor F u (edgeUniverse n) (interlaces w) (interlaces w'))

theorem log_admissible_bound {n : Nat} (k : C) (g : Option C) (eps : Bool)
    (w w' : List (Fin n)) (h : differenceGraph w w' ≠ []) (ha : GaugeAdmissible k g eps) :
    8 * 3^n ≤ 27 * logMismatchCount (gauge k g eps) w w' := by
  rw [log_mismatch_eq_graph, signal_gauge]
  exact admissible_all_graph_bound k g eps _ (differenceGraph_simple w w') h ha

theorem log_admissible_equality_iff {n : Nat} (k : C) (g : Option C) (eps : Bool)
    (w w' : List (Fin n)) (h : differenceGraph w w' ≠ []) :
    27 * logMismatchCount (gauge k g eps) w w' = 8 * 3^n ↔ IsC4OrGaugedP3 k g (differenceGraph w w') := by
  rw [log_mismatch_eq_graph, signal_gauge]
  exact graph_equality_iff k g eps _ (differenceGraph_simple w w') h

theorem log_original_second_iff {n : Nat}
    (w w' : List (Fin n)) (h : differenceGraph w w' ≠ []) :
    243 * logMismatchCount (gauge 0 none false) w w' = 80 * 3^n ↔ IsK24 (differenceGraph w w') := by
  rw [log_mismatch_eq_graph, signal_gauge]
  exact original_second_equality_iff _ (differenceGraph_simple w w') h

def wordC4 : List (Fin 4) := [0,1,2,3,1,0,3,2]
def wordK24 : List (Fin 6) := [0,1,2,3,4,5,1,0,5,4,3,2]
def wordP3 : List (Fin 3) := [0,1,2,1,0,2]
def wordK2 : List (Fin 2) := [0,1,0,1]

def disjointWord (n : Nat) : List (Fin n) := (vertexUniverse n).flatMap (fun x => [x,x])

theorem wordC4_certificate : DoubleOccurrence wordC4 ∧ DoubleOccurrence (disjointWord 4) ∧
    differenceGraph wordC4 (disjointWord 4) = c4Edges := by
  unfold DoubleOccurrence
  decide +kernel

theorem wordK24_certificate : DoubleOccurrence wordK24 ∧ DoubleOccurrence (disjointWord 6) ∧
    differenceGraph wordK24 (disjointWord 6) = k24Edges := by
  unfold DoubleOccurrence
  decide +kernel

theorem wordP3_certificate : DoubleOccurrence wordP3 ∧ DoubleOccurrence (disjointWord 3) ∧
    differenceGraph wordP3 (disjointWord 3) = [(0,2),(1,2)] := by
  unfold DoubleOccurrence
  decide +kernel

theorem wordK2_certificate : DoubleOccurrence wordK2 ∧ DoubleOccurrence (disjointWord 2) ∧
    differenceGraph wordK2 (disjointWord 2) = [(0,1)] := by
  unfold DoubleOccurrence
  decide +kernel

end ViramelisI.Quadratic
