module
public import TableExclusion

@[expose] public section
namespace ViramelisI.Quadratic
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def orient {n : Nat} (e : Edge (Fin n)) : Edge (Fin n) :=
  if e.1 ≤ e.2 then e else (e.2,e.1)

theorem tableSignal_orient {n : Nat} (F : C → C → Bool) (h : ∀ a b, F a b = F b a)
    (u : Fin n → C) (es : List (Edge (Fin n))) : tableSignal F u (es.map orient) = tableSignal F u es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    change (tableSignal F u (rest.map orient) ^^ F (u (orient e).1) (u (orient e).2)) =
      (tableSignal F u rest ^^ F (u e.1) (u e.2))
    rw [ih]
    by_cases he : e.1 ≤ e.2 <;> simp [orient, he, h (u e.2) (u e.1)]

theorem tableSignal_perm {V : Type} (F : C → C → Bool) (u : V → C) {es fs : List (Edge V)}
    (h : es.Perm fs) : tableSignal F u es = tableSignal F u fs := by
  induction h with
  | nil => rfl
  | cons e _ ih =>
    exact congrArg (fun b => b ^^ F (u e.1) (u e.2)) ih
  | swap e f l =>
    change ((tableSignal F u l ^^ F (u e.1) (u e.2)) ^^ F (u f.1) (u f.2)) =
      ((tableSignal F u l ^^ F (u f.1) (u f.2)) ^^ F (u e.1) (u e.2))
    rw [Bool.xor_assoc, Bool.xor_assoc, Bool.xor_comm (F (u e.1) (u e.2))]
  | trans _ _ h1 h2 => exact h1.trans h2

theorem maskTable_symm (m : Nat) (a b : C) : maskTable m a b = maskTable m b a := by
  simp [maskTable, Classification.entry, Nat.min_comm, Nat.max_comm]

private theorem orient_count_lt {n : Nat} (es : List (Edge (Fin n))) (a b : Fin n) (h : a < b) :
    (es.map orient).count (a,b) = edgeCount a b es := by
  rw [List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro e he
  simp only [Function.comp_def, beq_iff_eq, between, decide_eq_true_eq]
  by_cases hh : e.1 ≤ e.2
  · simp only [orient, hh, if_true, Prod.ext_iff]
    constructor
    · exact Or.inl
    · rintro (he' | ⟨h1,h2⟩)
      · exact he'
      · rw [h1,h2] at hh
        omega
  · simp only [orient, hh, if_false, Prod.ext_iff]
    constructor
    · rintro ⟨h1,h2⟩
      exact Or.inr ⟨h2,h1⟩
    · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
      · rw [h1,h2] at hh
        exact (hh (Fin.le_of_lt h)).elim
      · exact ⟨h2,h1⟩

private theorem orient_strict {n : Nat} (e : Edge (Fin n)) (h : e.1 ≠ e.2) :
    (orient e).1 < (orient e).2 := by
  by_cases he : e.1 ≤ e.2
  · simp only [orient, he, if_true]
    omega
  · simp only [orient, he, if_false]
    omega

theorem orient_preserves_count {n : Nat} (es : List (Edge (Fin n))) (a b : Fin n) :
    edgeCount a b (es.map orient) = edgeCount a b es := by
  unfold edgeCount
  rw [List.countP_map]
  apply List.countP_congr
  intro e _
  by_cases he : e.1 ≤ e.2
  · simp [orient, he]
  · simp [orient, he, between, and_comm, or_comm]

theorem orient_count_outside {n : Nat} (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (a b : Fin n) (h : ¬ a < b) : (es.map orient).count (a,b) = 0 := by
  apply List.count_eq_zero.mpr
  intro hm
  obtain ⟨e,he,hq⟩ := List.mem_map.mp hm
  have hh := orient_strict e (hs.1 e he)
  rw [hq] at hh
  exact h hh

theorem fourCanonical_perm (es : List (Edge (Fin 4))) (hs : SimpleEdges es) :
    (es.map orient).Perm (witnessK4.filter fun e => decide (0 < edgeCount e.1 e.2 es)) := by
  apply List.perm_iff_count.mpr
  rintro ⟨a,b⟩
  have hb : ∀ a b : Fin 4, witnessK4.count (a,b) = if a < b then 1 else 0 := by decide +kernel
  by_cases ht : a < b
  · rw [orient_count_lt es a b ht]
    have h1 := hs.2 a b (Fin.ne_of_lt ht)
    by_cases hc : edgeCount a b es = 0
    · rw [hc]
      symm
      apply List.count_eq_zero.mpr
      intro he
      have hh := (List.mem_filter.mp he).2
      simp [hc] at hh
    · have hpos : 0 < edgeCount a b es := by omega
      have hkeep : (fun e : Edge (Fin 4) => (decide (0 < edgeCount e.1 e.2 es) : Bool)) (a,b) = true := by
        exact decide_eq_true hpos
      have hfc := List.count_filter (l := witnessK4) (p := fun e => decide (0 < edgeCount e.1 e.2 es)) (a := (a,b)) hkeep
      rw [hfc, hb a b, if_pos ht]
      omega
  · rw [orient_count_outside es hs a b ht]
    symm
    apply List.count_eq_zero.mpr
    intro hm
    have hh := (List.mem_filter.mp hm).1
    have h0 := hb a b
    rw [if_neg ht] at h0
    exact (List.count_eq_zero.mp h0) hh

def sixEdges (a b c d e f : Bool) : List (Edge (Fin 4)) :=
  ([(if a then some (0,1) else none), (if b then some (0,2) else none),
    (if c then some (0,3) else none), (if d then some (1,2) else none),
    (if e then some (1,3) else none), (if f then some (2,3) else none)] :
      List (Option (Edge (Fin 4)))).filterMap id

theorem four_filter_six (p : Edge (Fin 4) → Bool) :
    witnessK4.filter p = sixEdges (p (0,1)) (p (0,2)) (p (0,3)) (p (1,2)) (p (1,3)) (p (2,3)) := by
  unfold witnessK4 sixEdges
  simp only [List.filter_cons, List.filter_nil]
  generalize p (0,1) = a, p (0,2) = b, p (0,3) = c,
    p (1,2) = d, p (1,3) = e, p (2,3) = f
  revert a b c d e f
  decide +kernel

theorem identity_four_uniform_graph : TableWin Classification.identityMask 4 := by
  intro es hs hh
  let p (e : Edge (Fin 4)) := decide (0 < edgeCount e.1 e.2 es)
  let fs := witnessK4.filter p
  have hp : (es.map orient).Perm fs := fourCanonical_perm es hs
  have hn : fs ≠ [] := by
    intro h
    have hx := hp.length_eq
    rw [h,List.length_map] at hx
    exact hh (List.length_eq_zero_iff.mp hx)
  have he : maskOnes Classification.identityMask es = maskOnes Classification.identityMask fs := by
    unfold maskOnes tableOnes
    apply roleMass_congr
    intro u
    rw [← tableSignal_orient _ (maskTable_symm _) u es, tableSignal_perm _ _ hp]
  rw [he]
  have hw : ∀ a b c d e f : Bool, sixEdges a b c d e f ≠ [] →
      8 * 3^4 ≤ 27 * maskOnes Classification.identityMask (sixEdges a b c d e f) := by
    decide +kernel
  dsimp only [fs] at hn ⊢
  rw [four_filter_six p] at hn ⊢
  exact hw _ _ _ _ _ _ hn

theorem four_table_classification {m : Fin 64} :
    TableWin m.val 4 ↔ (Classification.predicted.contains m.val = true ∨ m.val = Classification.identityMask) := by
  constructor
  · exact four_win_only_candidates
  · rintro (h | h)
    · exact predicted_win 4 h
    · rw [h]
      exact identity_four_uniform_graph

end ViramelisI.Quadratic
