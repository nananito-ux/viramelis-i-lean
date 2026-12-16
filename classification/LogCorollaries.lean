module
public import ExactLogs

@[expose] public section
namespace ViramelisI.Quadratic

theorem winningMasks_log_iff {n : Nat} (h : 4 ≤ n) (m : Fin 64) :
    m.val ∈ winningMasks n ↔ LogWin m.val n :=
  (winningMasks_iff h m).trans (logWin_iff_graphWin h).symm

theorem log_original_second_lower {n : Nat} (w w' : List (Fin n)) (h : differenceGraph w w' ≠ [])
    (hc : ¬ IsC4 (differenceGraph w w')) :
    80 * 3^n ≤ 243 * logMismatchCount (gauge 0 none false) w w' := by
  rw [log_mismatch_eq_graph, signal_gauge]
  exact original_second_lower _ (differenceGraph_simple w w') h hc

theorem log_original_small_second_lower {n : Nat} (w w' : List (Fin n)) (h : differenceGraph w w' ≠ [])
    (hc : ¬ IsC4 (differenceGraph w w')) (h4 : 4 ≤ n) (h5 : n ≤ 5) :
    3^n ≤ 3 * logMismatchCount (gauge 0 none false) w w' := by
  rw [log_mismatch_eq_graph, signal_gauge]
  exact original_small_second_lower _ (differenceGraph_simple w w') h hc h4 h5

theorem log_c4_attains {n : Nat} (h : 4 ≤ n) (k : C) (g : Option C) (e : Bool) :
    ∃ w w' : List (Fin n), DoubleOccurrence w ∧ DoubleOccurrence w' ∧ differenceGraph w w' ≠ [] ∧
      27 * logMismatchCount (gauge k g e) w w' = 8 * 3^n := by
  obtain ⟨h0,h1,h2⟩ := wordC4_certificate
  let w := padWord h wordC4
  let w' := padWord h (disjointWord 4)
  have hP := differenceGraph_pad_perm h wordC4 (disjointWord 4)
  have hne : differenceGraph w w' ≠ [] := by
    intro hz
    change (differenceGraph w w').Perm _ at hP
    rw [hz,h2] at hP
    have hh := hP.length_eq
    change 0 = 4 at hh
    contradiction
  have hh : 27 * logMismatchCount (gauge k g e) wordC4 (disjointWord 4) = 8 * 3^4 := by
    rw [log_mismatch_eq_graph, signal_gauge, h2]
    exact equality_from_shape k g e c4Edges c4_base_simple
      ⟨0,1,by decide,c4_base_shape,Or.inl (by decide)⟩
  have hp : 3^(n-4) * 3^4 = 3^n := by rw [← Nat.pow_add, Nat.sub_add_cancel h]
  refine ⟨w,w',padWord_double h _ h0,padWord_double h _ h1,hne,?_⟩
  change 27 * logMismatchCount (gauge k g e) (padWord h wordC4) (padWord h (disjointWord 4)) = _
  rw [logMismatch_pad h, ← Nat.mul_assoc, Nat.mul_comm 27, Nat.mul_assoc, hh,
      ← Nat.mul_assoc, Nat.mul_comm (3^(n-4)) 8, Nat.mul_assoc, hp]

theorem log_k24_attains {n : Nat} (h : 6 ≤ n) :
    ∃ w w' : List (Fin n), DoubleOccurrence w ∧ DoubleOccurrence w' ∧ differenceGraph w w' ≠ [] ∧
      243 * logMismatchCount (gauge 0 none false) w w' = 80 * 3^n := by
  obtain ⟨h0,h1,h2⟩ := wordK24_certificate
  let w := padWord h wordK24
  let w' := padWord h (disjointWord 6)
  have hP := differenceGraph_pad_perm h wordK24 (disjointWord 6)
  have hne : differenceGraph w w' ≠ [] := by
    intro hz
    change (differenceGraph w w').Perm _ at hP
    rw [hz,h2] at hP
    have hh := hP.length_eq
    change 0 = 8 at hh
    contradiction
  have hh : 243 * logMismatchCount (gauge 0 none false) wordK24 (disjointWord 6) = 80 * 3^6 := by
    rw [log_mismatch_eq_graph, signal_gauge, h2]
    exact original_twoCenter_four 0 1 k24Edges (by decide) k24_base_simple k24_base_shape (by decide)
  have hp : 3^(n-6) * 3^6 = 3^n := by rw [← Nat.pow_add, Nat.sub_add_cancel h]
  refine ⟨w,w',padWord_double h _ h0,padWord_double h _ h1,hne,?_⟩
  change 243 * logMismatchCount (gauge 0 none false) (padWord h wordK24) (padWord h (disjointWord 6)) = _
  rw [logMismatch_pad h, ← Nat.mul_assoc, Nat.mul_comm 243, Nat.mul_assoc, hh,
      ← Nat.mul_assoc, Nat.mul_comm (3^(n-6)) 80, Nat.mul_assoc, hp]

theorem log_one_edge_attains {n : Nat} (h : 2 ≤ n) :
    ∃ w w' : List (Fin n), DoubleOccurrence w ∧ DoubleOccurrence w' ∧ differenceGraph w w' ≠ [] ∧
      ¬ IsC4 (differenceGraph w w') ∧ 3 * logMismatchCount (gauge 0 none false) w w' = 3^n := by
  obtain ⟨h0,h1,h2⟩ := wordK2_certificate
  let w := padWord h wordK2
  let w' := padWord h (disjointWord 2)
  have hP := differenceGraph_pad_perm h wordK2 (disjointWord 2)
  rw [h2] at hP
  have hlen : (differenceGraph w w').length = 1 := hP.length_eq
  have hne : differenceGraph w w' ≠ [] := by
    intro hz
    rw [hz] at hlen
    contradiction
  have hc : ¬ IsC4 (differenceGraph w w') := by
    rintro ⟨i,j,hij,ht,hdegree⟩
    have hl := twoCenter_edge_length i j _ hij (differenceGraph_simple w w').1 ht
    rw [hlen, hdegree] at hl
    contradiction
  have hh : 3 * logMismatchCount (gauge 0 none false) wordK2 (disjointWord 2) = 3^2 := by decide +kernel
  have hp : 3^(n-2) * 3^2 = 3^n := by rw [← Nat.pow_add, Nat.sub_add_cancel h]
  refine ⟨w,w',padWord_double h _ h0,padWord_double h _ h1,hne,hc,?_⟩
  change 3 * logMismatchCount (gauge 0 none false) (padWord h wordK2) (padWord h (disjointWord 2)) = _
  rw [logMismatch_pad h, ← Nat.mul_assoc, Nat.mul_comm 3, Nat.mul_assoc, hh, hp]

end ViramelisI.Quadratic
