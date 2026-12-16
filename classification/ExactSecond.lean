module
public import FourImpossible

@[expose] public section
namespace ViramelisI.Quadratic

def IsC4 {n : Nat} (es : List (Edge (Fin n))) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ IsTwoCenter i j es ∧ (neighbors i es).length = 2

def IsK24 {n : Nat} (es : List (Edge (Fin n))) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ IsTwoCenter i j es ∧ (neighbors i es).length = 4

theorem original_graph_small_shape {n : Nat} (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (hne : es ≠ []) (hh : 243 * graphOnes 0 none false es ≤ 80 * 3^n) :
    IsC4 es ∨ IsK24 es := by
  have hex : ∃ v, (neighbors v es).length = 2 := by
    by_cases hz : ∃ v, (neighbors v es).length = 2
    · exact hz
    · have hD (v : Fin n) (hv : 0 < (neighbors v es).length) : (neighbors v es).length = 4 := by
        rcases original_second_degree_restriction v es hs.1 (simple_neighbor_nodup es hs v) hh with h0 | h2 | h4
        · omega
        · exact (hz ⟨v,h2⟩).elim
        · exact h4
      exact (all_degree_four_impossible es hs hne hD hh).elim
  obtain ⟨v,hv⟩ := hex
  have hvnodup := simple_neighbor_nodup es hs v
  obtain ⟨i,j,hij,hn⟩ : ∃ i j, i ≠ j ∧ neighbors v es = [i,j] := by
    cases hx : neighbors v es with
    | nil => simp [hx] at hv
    | cons i l =>
      cases l with
      | nil => simp [hx] at hv
      | cons j l =>
        cases l with
        | nil =>
          refine ⟨i,j,?_,rfl⟩
          simpa [hx] using hvnodup
        | cons a l => simp [hx] at hv
  have hvi : v ≠ i := by
    intro he
    subst i
    have hh := neighbor_count v v es hs.1
    rw [loopless_self_count v es hs.1] at hh
    exact (List.count_eq_zero.mp hh) (by simp [hn])
  have hvj : v ≠ j := by
    intro he
    subst j
    have hh := neighbor_count v v es hs.1
    rw [loopless_self_count v es hs.1] at hh
    exact (List.count_eq_zero.mp hh) (by simp [hn])
  have hshape := degree_two_under_second_has_two_centers v i j es hs hn hij hvi hvj hh
  have hpos : 0 < (neighbors i es).length := by
    have hh := edgeCount_eq_one_of_neighbor es v i hs (by simp [hn])
    rw [edgeCount_symm v i, ← neighbor_count i v es hs.1] at hh
    cases hx : neighbors i es with
    | nil => simp [hx] at hh
    | cons => simp
  rcases original_twoCenter_restrict_small i j es hij hs hshape hpos hh with h2 | h4
  · exact Or.inl ⟨i,j,hij,hshape,h2⟩
  · exact Or.inr ⟨i,j,hij,hshape,h4⟩

theorem original_equality_iff {n : Nat} (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (hne : es ≠ []) :
    27 * graphOnes 0 none false es = 8 * 3^n ↔ IsC4 es := by
  rw [graph_equality_iff 0 none false es hs hne]
  have h0 : square (t 0 none) = 0 := by decide +kernel
  simp [IsC4OrGaugedP3, IsC4, h0]

theorem original_second_lower {n : Nat} (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (hne : es ≠ []) (hc : ¬ IsC4 es) :
    80 * 3^n ≤ 243 * graphOnes 0 none false es := by
  by_cases hh : 243 * graphOnes 0 none false es ≤ 80 * 3^n
  · rcases original_graph_small_shape es hs hne hh with he | ⟨i,j,hij,h2,h4⟩
    · exact (hc he).elim
    · have hh := original_twoCenter_four i j es hij hs h2 h4
      omega
  · omega

theorem original_second_equality_iff {n : Nat} (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (hne : es ≠ []) :
    243 * graphOnes 0 none false es = 80 * 3^n ↔ IsK24 es := by
  constructor
  · intro h
    rcases original_graph_small_shape es hs hne (by omega) with hc | h4
    · have he := (original_equality_iff es hs hne).mpr hc
      have hp : 0 < 3^n := Nat.pow_pos (by decide)
      omega
    · exact h4
  · rintro ⟨i,j,hij,ht,h4⟩
    exact original_twoCenter_four i j es hij hs ht h4

theorem isK24_size {n : Nat} (es : List (Edge (Fin n))) (hs : SimpleEdges es) (h : IsK24 es) :
    6 ≤ n := by
  obtain ⟨i,j,hij,ht,h4⟩ := h
  have ⟨hi,hj⟩ := center_neighbor_exclusions i j es hs.1 ht
  have hn : (i :: j :: neighbors i es).Nodup := by
    simp [hij, hi, hj, simple_neighbor_nodup es hs i]
  have hh := distinct_length_le n _ hn
  simpa [h4] using hh

theorem original_small_second_lower {n : Nat} (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (hne : es ≠ []) (hc : ¬ IsC4 es) (h4 : 4 ≤ n) (h5 : n ≤ 5) :
    3^n ≤ 3 * graphOnes 0 none false es := by
  have hr := original_second_lower es hs hne hc
  by_cases hn : n = 4
  · subst n
    simp only [show (3:Nat)^4 = 81 by decide] at hr ⊢
    omega
  · have hh : n = 5 := by omega
    subst n
    simp only [show (3:Nat)^5 = 243 by decide] at hr ⊢
    have hx : ¬ 243 * graphOnes 0 none false es = 80 * 243 := by
      intro h
      have hh := (original_second_equality_iff es hs hne).mp (by simpa using h)
      have := isK24_size es hs hh
      omega
    omega

end ViramelisI.Quadratic
