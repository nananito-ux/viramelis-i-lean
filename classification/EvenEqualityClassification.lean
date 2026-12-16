module
public import TwoCenterCounts

@[expose] public section
namespace ViramelisI.Quadratic

def SimpleEdges {V : Type} [DecidableEq V] (es : List (Edge V)) : Prop :=
  (∀ e ∈ es, e.1 ≠ e.2) ∧ (∀ a b, a ≠ b → edgeCount a b es ≤ 1)

theorem simple_neighbor_nodup {V : Type} [DecidableEq V] (es : List (Edge V))
    (h : SimpleEdges es) (v : V) : (neighbors v es).Nodup := by
  apply List.nodup_iff_count.mpr
  intro a
  rw [neighbor_count v a es h.1]
  by_cases ha : v = a
  · subst a
    rw [loopless_self_count v es h.1]
    omega
  · exact h.2 v a ha

private theorem edge_partition_count {V : Type} [DecidableEq V] (i j : V) (es : List (Edge V))
    (h : ∀ e ∈ es, (meets i e ^^ meets j e) = true) :
    es.countP (meets i) + es.countP (meets j) = es.length := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have hh := h e (by simp)
    have hr := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.countP_cons, List.length_cons]
    cases hi : meets i e <;> cases hj : meets j e <;> simp_all <;> omega

theorem twoCenter_edge_length {V : Type} [DecidableEq V] (i j : V) (es : List (Edge V))
    (hij : i ≠ j) (hloop : ∀ e ∈ es, e.1 ≠ e.2) (ht : IsTwoCenter i j es) :
    es.length = 2 * (neighbors i es).length := by
  have he := twoCenter_edges i j es hloop ht
  have hx (e : Edge V) (hm : e ∈ es) : (meets i e ^^ meets j e) = true := by
    rcases he e hm with (⟨hi | hj, ni, nj⟩ | ⟨hi | hj, ni, nj⟩)
    · simp [meets, hi, hij, ni, nj]
    · simp [meets, hj, Ne.symm hij, ni, nj]
    · simp [meets, hi, hij, ni, nj]
    · simp [meets, hj, Ne.symm hij, ni, nj]
  have hi := edge_partition_count i j es hx
  rw [← neighbors_length i es, ← neighbors_length j es,
      ← (center_neighbors_perm i j es hloop ht).length_eq] at hi
  omega

def IsC4OrGaugedP3 {n : Nat} (k : C) (g : Option C) (es : List (Edge (Fin n))) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ IsTwoCenter i j es ∧
    ((neighbors i es).length = 2 ∨ ((neighbors i es).length = 1 ∧ square (t k g) ≠ 0))

theorem even_equality_shape {n : Nat} (v : Fin n) (k : C) (g : Option C) (eps : Bool)
    (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (he : (neighbors v es).length % 2 = 0) (hd : 2 ≤ (neighbors v es).length)
    (h : 27 * graphOnes k g eps es = 8 * 3^n) :
    IsC4OrGaugedP3 k g es := by
  have hb : constantTerm eps es.length = false := by
    cases hh : constantTerm eps es.length
    · rfl
    · have ht := graphOnes_complemented k g eps es hh
      have hp : 0 < 3^n := Nat.pow_pos (by decide)
      omega
  have ht := graphOnes_exact k g eps es
  rw [hb] at ht
  change 3 * graphOnes k g eps es = 2 * graphNonzeroCount k g es at ht
  have hq : 4 * 3^n = 9 * graphNonzeroCount k g es := by omega
  have hv := simple_neighbor_nodup es hs v
  have hd2 := (graphNonzeroCount_even_equality v k g es hs.1 hv he hd hq).1
  obtain ⟨i,j,hij,hn⟩ : ∃ i j, i ≠ j ∧ neighbors v es = [i,j] := by
    cases hx : neighbors v es with
    | nil => simp [hx] at hd2
    | cons i l =>
      cases l with
      | nil => simp [hx] at hd2
      | cons j l =>
        cases l with
        | nil =>
          refine ⟨i,j,?_,rfl⟩
          simpa [hx] using hv
        | cons a l => simp [hx] at hd2
  have hshape := even_equality_two_center v i j k g es hs.1 hs.2 hn hij hq
  have hpos : 0 < (neighbors i es).length := by
    have hh := neighbor_count v i es hs.1
    rw [hn] at hh
    have hi : 0 < edgeCount i v es := by
      rw [edgeCount_symm i v, ← hh]
      simp [Ne.symm hij]
    have hj := neighbor_count i v es hs.1
    cases hl : neighbors i es with
    | nil => simp [hl] at hj; omega
    | cons => simp
  exact ⟨i,j,hij,hshape,
      twoCenter_equality_leaves i j k g es hij hs.1 hshape (simple_neighbor_nodup es hs i) hpos hq⟩

theorem equality_from_shape {n : Nat} (k : C) (g : Option C) (eps : Bool)
    (es : List (Edge (Fin n))) (hs : SimpleEdges es) (hshape : IsC4OrGaugedP3 k g es) :
    27 * graphOnes k g eps es = 8 * 3^n := by
  obtain ⟨i,j,hij,ht,hr⟩ := hshape
  have he := twoCenter_edge_length i j es hij hs.1 ht
  have hb : constantTerm eps es.length = false := by simp [constantTerm, he]
  have heq := graphOnes_exact k g eps es
  rw [hb] at heq
  change 3 * graphOnes k g eps es = 2 * graphNonzeroCount k g es at heq
  have hl := simple_neighbor_nodup es hs i
  have hn := distinct_length_le n _ hl
  have hh := twoCenter_sample_counts i j k g es hij hs.1 ht hl
  rcases hr with h2 | ⟨h1,hg⟩
  · simp only [h2, parityScalar] at hh
    have hpow : 3^n = 3^(n-2) * 9 := by
      calc
        3^n = 3^((n-2)+2) := congrArg (fun x => (3 : Nat)^x) (by omega)
        _ = _ := by rw [Nat.pow_add]
    have hc : nonzeroSumCount 2 = 6 := by decide +kernel
    simp [hc] at hh
    omega
  · simp only [h1, parityScalar] at hh
    have hpow : 3^n = 3^(n-1) * 3 := by
      calc
        3^n = 3^((n-1)+1) := congrArg (fun x => (3 : Nat)^x) (by omega)
        _ = _ := by rw [Nat.pow_add]
    have hc : nonzeroSumCount 1 = 3 := by decide +kernel
    simp [hc, hg] at hh
    omega

end ViramelisI.Quadratic
