module
public import FiniteBridge

@[expose] public section
namespace ViramelisI.Quadratic

def TableWin (m n : Nat) : Prop :=
  ∀ es : List (Edge (Fin n)), SimpleEdges es → es ≠ [] → 8 * 3^n ≤ 27 * maskOnes m es

theorem small_table_bound {a m n : Nat} (h : m ≤ n) (w : TableWin a n)
    (es : List (Edge (Fin m))) (hs : SimpleEdges es) (hn : es ≠ []) :
    8 * 3^m ≤ 27 * maskOnes a es := by
  let f := Fin.castLE h
  have hw := w (mapEdges f es) (simple_map (castLE_inj h) es hs) (by
    intro he
    have hh := congrArg List.length he
    change (es.map (fun x => (f x.1,f x.2))).length = 0 at hh
    rw [List.length_map] at hh
    exact hn (List.length_eq_zero_iff.mp hh))
  change 8 * 3^n ≤ 27 * maskOnes a (mapEdges (Fin.castLE h) es) at hw
  rw [maskOnes_castLE h] at hw
  have hp : 3^(n-m) * 3^m = 3^n := by rw [← Nat.pow_add, Nat.sub_add_cancel h]
  rw [← hp] at hw
  have hh : 3^(n-m) * (8 * 3^m) ≤ 3^(n-m) * (27 * maskOnes a es) := by
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hw
  exact Nat.le_of_mul_le_mul_left hh (Nat.pow_pos (by decide))

def witnessC4 : List (Edge (Fin 4)) := [(0,1),(0,3),(1,2),(2,3)]

def witnessK2 : List (Edge (Fin 2)) := [(0,1)]
def witnessK3 : List (Edge (Fin 3)) := [(0,1),(0,2),(1,2)]
def witnessK4 : List (Edge (Fin 4)) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def witnessK5 : List (Edge (Fin 5)) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

theorem witnessC4_simple : SimpleEdges witnessC4 := by unfold SimpleEdges; decide +kernel
theorem witnessK2_simple : SimpleEdges witnessK2 := by unfold SimpleEdges; decide +kernel
theorem witnessK3_simple : SimpleEdges witnessK3 := by unfold SimpleEdges; decide +kernel
theorem witnessK4_simple : SimpleEdges witnessK4 := by unfold SimpleEdges; decide +kernel
theorem witnessK5_simple : SimpleEdges witnessK5 := by unfold SimpleEdges; decide +kernel

theorem large_win_predicted {m : Fin 64} {n : Nat} (hn : 5 ≤ n) (w : TableWin m.val n) :
    Classification.predicted.contains m.val = true := by
  have hC := small_table_bound (m:=4) (by omega) w witnessC4 witnessC4_simple (by decide)
  have h2 := small_table_bound (m:=2) (by omega) w witnessK2 witnessK2_simple (by decide)
  have h3 := small_table_bound (m:=3) (by omega) w witnessK3 witnessK3_simple (by decide)
  have h4 := small_table_bound (m:=4) (by omega) w witnessK4 witnessK4_simple (by decide)
  have h5 := small_table_bound hn w witnessK5 witnessK5_simple (by decide)
  simp only [maskOnes_agrees_finite,
    show natEdges witnessC4 = Classification.fourCycle by decide,
    show natEdges witnessK2 = Classification.clique 2 by decide,
    show natEdges witnessK3 = Classification.clique 3 by decide,
    show natEdges witnessK4 = Classification.clique 4 by decide,
    show natEdges witnessK5 = Classification.clique 5 by decide] at *
  have hp : Classification.passWitnesses m.val = true := by
    simp [Classification.passWitnesses, Classification.meets, hC, h2, h3, h4, h5]
  have hm : m.val ∈ Classification.witnessSurvivors := by
    simp [Classification.witnessSurvivors, m.isLt, hp]
  rw [Classification.all_larger_candidates_exact] at hm
  exact (List.mem_filter.mp hm).2

theorem predicted_win {m : Fin 64} (n : Nat) (hm : Classification.predicted.contains m.val = true) :
    TableWin m.val n := by
  obtain ⟨k,q,eps,ha,hm⟩ := (predicted_gaugeMask m).mp hm
  intro es hs hh
  simpa only [maskOnes, hm, gaugeMask_correct, signal_gauge] using
    admissible_all_graph_bound k (gaugeParam q) eps es hs hh ha

theorem large_table_classification {m : Fin 64} {n : Nat} (hn : 5 ≤ n) :
    TableWin m.val n ↔ Classification.predicted.contains m.val = true :=
  ⟨large_win_predicted hn, predicted_win n⟩

theorem four_win_only_candidates {m : Fin 64} (w : TableWin m.val 4) :
    Classification.predicted.contains m.val = true ∨ m.val = Classification.identityMask := by
  have hC := small_table_bound (m:=4) (by decide) w witnessC4 witnessC4_simple (by decide)
  have h2 := small_table_bound (m:=2) (by decide) w witnessK2 witnessK2_simple (by decide)
  have h3 := small_table_bound (m:=3) (by decide) w witnessK3 witnessK3_simple (by decide)
  have h4 := small_table_bound (m:=4) (by decide) w witnessK4 witnessK4_simple (by decide)
  simp only [maskOnes_agrees_finite,
    show natEdges witnessC4 = Classification.fourCycle by decide,
    show natEdges witnessK2 = Classification.clique 2 by decide,
    show natEdges witnessK3 = Classification.clique 3 by decide,
    show natEdges witnessK4 = Classification.clique 4 by decide] at *
  have hp : Classification.passFourWitnesses m.val = true := by
    simp [Classification.passFourWitnesses, Classification.meets, hC, h2, h3, h4]
  have hm : m.val ∈ Classification.fourWitnessSurvivors := by
    simp [Classification.fourWitnessSurvivors, m.isLt, hp]
  rw [Classification.four_candidates_exact] at hm
  simpa using (List.mem_filter.mp hm).2

end ViramelisI.Quadratic
