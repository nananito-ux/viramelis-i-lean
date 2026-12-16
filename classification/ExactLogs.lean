module
public import LogPadding
public import IdentityEquality

@[expose] public section
namespace ViramelisI.Quadratic

theorem differenceGraph_nodup {n : Nat} (w w' : List (Fin n)) :
    (differenceGraph w w').Nodup := List.Nodup.sublist List.filter_sublist (dedupList_nodup _)

theorem mem_differenceGraph {n : Nat} (w w' : List (Fin n)) (a b : Fin n) :
    (a,b) ∈ differenceGraph w w' ↔ a < b ∧ (interlaces w (a,b) ^^ interlaces w' (a,b)) = true := by
  rw [differenceGraph, List.mem_filter, mem_edgeUniverse]

theorem differenceGraph_pad_perm {m n : Nat} (h : m ≤ n) (w w' : List (Fin m)) :
    (differenceGraph (padWord h w) (padWord h w')).Perm
      (mapEdges (Fin.castLE h) (differenceGraph w w')) := by
  let f := Fin.castLE h
  have hf : Function.Injective f := castLE_inj h
  have hn := differenceGraph_nodup (padWord h w) (padWord h w')
  have hm : (mapEdges f (differenceGraph w w')).Nodup := by
    exact List.Pairwise.map (fun e : Edge (Fin m) => (f e.1,f e.2))
      (fun p q hp he => hp (Prod.ext (hf (congrArg Prod.fst he)) (hf (congrArg Prod.snd he))))
      (differenceGraph_nodup w w')
  apply List.perm_iff_count.mpr
  rintro ⟨a,b⟩
  have hmem : (a,b) ∈ differenceGraph (padWord h w) (padWord h w') ↔
      (a,b) ∈ mapEdges f (differenceGraph w w') := by
    constructor
    · intro he
      obtain ⟨hab,hx⟩ := (mem_differenceGraph _ _ a b).mp he
      have hh : a.val < m ∧ b.val < m := by
        by_cases ha : a.val < m <;> by_cases hb : b.val < m
        · exact ⟨ha,hb⟩
        all_goals
          have hnew : m ≤ a.val ∨ m ≤ b.val := by omega
          rw [interlaces_pad_fresh h w a b (Fin.ne_of_lt hab) hnew,
              interlaces_pad_fresh h w' a b (Fin.ne_of_lt hab) hnew] at hx
          contradiction
      obtain ⟨i,rfl⟩ := (castLE_range h a).mpr hh.1
      obtain ⟨j,rfl⟩ := (castLE_range h b).mpr hh.2
      refine List.mem_map.mpr ⟨(i,j), ?_,rfl⟩
      rw [interlaces_pad_old h w i j, interlaces_pad_old h w' i j] at hx
      exact (mem_differenceGraph _ _ i j).mpr ⟨hab,hx⟩
    · intro he
      obtain ⟨⟨i,j⟩,hmr,he⟩ := List.mem_map.mp he
      change (f i,f j) = (a,b) at he
      cases he
      obtain ⟨hij,hp⟩ := (mem_differenceGraph _ _ i j).mp hmr
      apply (mem_differenceGraph _ _ (f i) (f j)).mpr
      exact ⟨hij, by rw [interlaces_pad_old h w i j, interlaces_pad_old h w' i j]; exact hp⟩
  have h1 := (List.nodup_iff_count.mp hn) (a,b)
  have h2 := (List.nodup_iff_count.mp hm) (a,b)
  by_cases h : (a,b) ∈ differenceGraph (padWord h w) (padWord h w')
  · have hpos1 := List.count_pos_iff.mpr h
    have hpos2 := List.count_pos_iff.mpr (hmem.mp h)
    have hA : (differenceGraph (padWord ‹m ≤ n› w) (padWord ‹m ≤ n› w')).count (a,b) = 1 := by omega
    change (mapEdges f (differenceGraph w w')).count (a,b) ≤ 1 at h2
    change 0 < (mapEdges f (differenceGraph w w')).count (a,b) at hpos2
    have hB : (mapEdges f (differenceGraph w w')).count (a,b) = 1 := by omega
    exact hA.trans hB.symm
  · have hz1 := List.count_eq_zero.mpr h
    have hz2 := List.count_eq_zero.mpr (fun hm => h (hmem.mpr hm))
    rw [hz1,hz2]

theorem logMismatch_pad {m n : Nat} (h : m ≤ n) (F : C → C → Bool) (w w' : List (Fin m)) :
    logMismatchCount F (padWord h w) (padWord h w') =
      3^(n-m) * logMismatchCount F w w' := by
  simp only [log_mismatch_eq_graph]
  have hp := differenceGraph_pad_perm h w w'
  have hh : tableOnes F (differenceGraph (padWord h w) (padWord h w')) =
      tableOnes F (mapEdges (Fin.castLE h) (differenceGraph w w')) := by
    apply roleMass_congr
    intro u
    exact congrArg Bool.toNat (tableSignal_perm F u hp)
  rw [hh,tableOnes_castLE]

def LogWin (m n : Nat) : Prop :=
  ∀ w w' : List (Fin n), DoubleOccurrence w → DoubleOccurrence w' → differenceGraph w w' ≠ [] →
    8 * 3^n ≤ 27 * logMismatchCount (maskTable m) w w'

theorem tableWin_logWin {m n : Nat} (h : TableWin m n) : LogWin m n := by
  intro w w' hw hw' he
  rw [log_mismatch_eq_graph]
  exact h _ (differenceGraph_simple w w') he

theorem small_log_bound {a m n : Nat} (h : m ≤ n) (w : LogWin a n)
    (x y : List (Fin m)) (hx : DoubleOccurrence x) (hy : DoubleOccurrence y)
    (hne : differenceGraph x y ≠ []) :
    8 * 3^m ≤ 27 * logMismatchCount (maskTable a) x y := by
  have hw := w (padWord h x) (padWord h y) (padWord_double h x hx) (padWord_double h y hy) (by
    intro he
    have hp := differenceGraph_pad_perm h x y
    rw [he] at hp
    have hh := hp.symm.eq_nil
    unfold mapEdges at hh
    exact hne (List.map_eq_nil_iff.mp hh))
  rw [logMismatch_pad] at hw
  have hp : 3^(n-m) * 3^m = 3^n := by rw [← Nat.pow_add, Nat.sub_add_cancel h]
  rw [← hp] at hw
  have hh : 3^(n-m) * (8 * 3^m) ≤ 3^(n-m) * (27 * logMismatchCount (maskTable a) x y) := by
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hw
  exact Nat.le_of_mul_le_mul_left hh (Nat.pow_pos (by decide))

def wordWitnessCycle : List (Fin 4) := [0,2,1,3,2,0,3,1]
def wordClique (n : Nat) : List (Fin n) := vertexUniverse n ++ vertexUniverse n

theorem log_witness_cycle : DoubleOccurrence wordWitnessCycle ∧ DoubleOccurrence (disjointWord 4) ∧
    differenceGraph wordWitnessCycle (disjointWord 4) = witnessC4 := by unfold DoubleOccurrence; decide +kernel
theorem log_witness_K2 : DoubleOccurrence (wordClique 2) ∧ DoubleOccurrence (disjointWord 2) ∧
    differenceGraph (wordClique 2) (disjointWord 2) = witnessK2 := by unfold DoubleOccurrence; decide +kernel
theorem log_witness_K3 : DoubleOccurrence (wordClique 3) ∧ DoubleOccurrence (disjointWord 3) ∧
    differenceGraph (wordClique 3) (disjointWord 3) = witnessK3 := by unfold DoubleOccurrence; decide +kernel
theorem log_witness_K4 : DoubleOccurrence (wordClique 4) ∧ DoubleOccurrence (disjointWord 4) ∧
    differenceGraph (wordClique 4) (disjointWord 4) = witnessK4 := by unfold DoubleOccurrence; decide +kernel
theorem log_witness_K5 : DoubleOccurrence (wordClique 5) ∧ DoubleOccurrence (disjointWord 5) ∧
    differenceGraph (wordClique 5) (disjointWord 5) = witnessK5 := by unfold DoubleOccurrence; decide +kernel

theorem log_bound_from_witness {k m n : Nat} (h : k ≤ n) (hw : LogWin m n)
    (x y : List (Fin k)) (es : List (Edge (Fin k)))
    (hx : DoubleOccurrence x ∧ DoubleOccurrence y ∧ differenceGraph x y = es) (hn : es ≠ []) :
    8 * 3^k ≤ 27 * maskOnes m es := by
  have hz := small_log_bound h hw x y hx.1 hx.2.1 (by rwa [hx.2.2])
  rwa [log_mismatch_eq_graph, hx.2.2] at hz

theorem logWin_iff_graphWin {m : Fin 64} {n : Nat} (hn : 4 ≤ n) :
    LogWin m.val n ↔ TableWin m.val n := by
  refine ⟨?_,tableWin_logWin⟩
  intro hw
  have hC := log_bound_from_witness (by omega : 4 ≤ n) hw _ _ _ log_witness_cycle (by decide)
  have h2 := log_bound_from_witness (by omega : 2 ≤ n) hw _ _ _ log_witness_K2 (by decide)
  have h3 := log_bound_from_witness (by omega : 3 ≤ n) hw _ _ _ log_witness_K3 (by decide)
  have h4 := log_bound_from_witness hn hw _ _ _ log_witness_K4 (by decide)
  simp only [maskOnes_agrees_finite,
    show natEdges witnessC4 = Classification.fourCycle by decide,
    show natEdges witnessK2 = Classification.clique 2 by decide,
    show natEdges witnessK3 = Classification.clique 3 by decide,
    show natEdges witnessK4 = Classification.clique 4 by decide] at *
  by_cases h4n : n = 4
  · subst n
    apply four_table_classification.mpr
    have hp : Classification.passFourWitnesses m.val = true := by
      simp [Classification.passFourWitnesses, Classification.meets, hC, h2, h3, h4]
    have hm : m.val ∈ Classification.fourWitnessSurvivors := by
      simp [Classification.fourWitnessSurvivors, m.isLt, hp]
    rw [Classification.four_candidates_exact] at hm
    simpa using (List.mem_filter.mp hm).2
  · have h5n : 5 ≤ n := by omega
    have h5 := log_bound_from_witness h5n hw _ _ _ log_witness_K5 (by decide)
    simp only [maskOnes_agrees_finite, show natEdges witnessK5 = Classification.clique 5 by decide] at h5
    apply (large_table_classification h5n).mpr
    have hp : Classification.passWitnesses m.val = true := by
      simp [Classification.passWitnesses, Classification.meets, hC, h2, h3, h4, h5]
    have hm : m.val ∈ Classification.witnessSurvivors := by
      simp [Classification.witnessSurvivors, m.isLt, hp]
    rw [Classification.all_larger_candidates_exact] at hm
    exact (List.mem_filter.mp hm).2

end ViramelisI.Quadratic
