module
public import LowWeightShape

@[expose] public section
namespace ViramelisI.Quadratic

theorem edgeCount_pos_mem {V : Type} [DecidableEq V] {es : List (Edge V)} {e : Edge V}
    (h : e ∈ es) : 0 < edgeCount e.1 e.2 es := by
  by_cases hz : edgeCount e.1 e.2 es = 0
  · exact ((List.countP_eq_zero.mp hz e h) (by simp [between])).elim
  · omega

theorem graphNonzeroCount_pos {n : Nat} (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hs : SimpleEdges es) (hh : es ≠ []) :
    0 < graphNonzeroCount k g es := by
  by_cases hz : graphNonzeroCount k g es = 0
  · rw [graphNonzeroCount_as_mass] at hz
    obtain ⟨e,he⟩ : ∃ e, e ∈ es := by
      cases es with
      | nil => contradiction
      | cons e rest => exact ⟨e, List.mem_cons_self⟩
    have hu (u : Fin n → K) : weightedGraph (square (t k g)) u es = 0 := by
      rw [← HQuad.eval_graph]
      exact HQuad.eval_all_of_mass_zero _ hz u
    have hn : e.1 ≠ e.2 := hs.1 e he
    have he0 := edgeCount_pos_mem he
    have he1 := hs.2 e.1 e.2 hn
    have hr := mixed_even_if_zero (square (t k g)) e.1 e.2 hn es hu
    change edgeCount e.1 e.2 es % 2 = 0 at hr
    omega
  · omega

theorem graph_low_length_one {n : Nat} (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (h : 3 * graphNonzeroCount k g es = 3^n) : es.length = 1 := by
  obtain ⟨i,j,hij,he⟩ := graph_low_single_pair k g es hs h
  have hc : edgeCount i j es = es.length := by
    apply List.countP_eq_length.mpr
    intro e hm
    have hpos := edgeCount_pos_mem hm
    by_cases hc : (e.1 = i ∧ e.2 = j) ∨ (e.1 = j ∧ e.2 = i)
    · simp [between, hc]
    · have hzero := he e.1 e.2 (hs.1 e hm) hc
      omega
  have ha := hs.2 i j hij
  have hnot : es ≠ [] := by
    intro he
    subst es
    have h0 : graphNonzeroCount k g ([] : List (Edge (Fin n))) = 0 := by
      have hh := roleMass_mul n 0 (fun _ => 1)
      simpa [graphNonzeroCount, graphForm, Bool.toNat] using hh
    have hn : 0 < 3^n := Nat.pow_pos (by decide)
    omega
  have hn : 0 < es.length := List.length_pos_iff.mpr hnot
  omega

def gaugeOneEdgeCount (k : C) (g : Option C) (eps : Bool) : Nat :=
  role3 fun y => role3 fun x => (gauge k g eps x y).toNat

theorem graphOnes_single {n : Nat} (i j : Fin n) (k : C) (g : Option C) (eps : Bool)
    (hij : i ≠ j) :
    9 * graphOnes k g eps ([(i,j)] : List (Edge (Fin n))) = 3^n * gaugeOneEdgeCount k g eps := by
  let f (u : Fin n → C) := (gauge k g eps (u i) (u j)).toNat
  have hf : graphOnes k g eps ([(i,j)] : List (Edge (Fin n))) = roleMass n f := by
    apply roleMass_congr
    intro u
    simp [graphSignal, f]
  have h := roleMass_pair i j f
  have hlocal (u : Fin n → C) : (role3 fun y => role3 fun x => f (roleSet i x (roleSet j y u))) =
      gaugeOneEdgeCount k g eps := by
    simp [role3, f, roleSet, Ne.symm hij, gaugeOneEdgeCount]
  rw [roleMass_congr n hlocal] at h
  rw [hf, ← h]
  have hh := roleMass_mul n (gaugeOneEdgeCount k g eps) (fun _ => 1)
  simp only [Nat.mul_one, roleMass_one] at hh
  rw [hh, Nat.mul_comm]

def GaugeAdmissible (k : C) (g : Option C) (eps : Bool) : Prop :=
  ¬ (eps = true ∧ g = some (k+k))

theorem gaugeAdmissible_one_edge (k : C) (g : Option C) (eps : Bool)
    (h : GaugeAdmissible k g eps) : 3 ≤ gaugeOneEdgeCount k g eps := by
  cases g with
  | none => revert k eps; unfold GaugeAdmissible; decide +kernel
  | some j => revert k j eps; unfold GaugeAdmissible; decide +kernel

/-- Every admissible table achieves the lower bound on every nonempty simple graph,
    without any parity restriction on the vertex degrees. -/
theorem admissible_all_graph_bound {n : Nat} (k : C) (g : Option C) (eps : Bool)
    (es : List (Edge (Fin n))) (hs : SimpleEdges es) (hne : es ≠ [])
    (ha : GaugeAdmissible k g eps) :
    8 * 3^n ≤ 27 * graphOnes k g eps es := by
  have hpos := graphNonzeroCount_pos k g es hs hne
  have hg := HQuad.mass_gap (HQuad.graph (square (t k g)) es) (by
    rw [← graphNonzeroCount_as_mass k g es]; exact hpos)
  rw [← graphNonzeroCount_as_mass k g es] at hg
  rcases hg with hlow | hhi
  · have hl := graph_low_length_one k g es hs hlow
    cases es with
    | nil => contradiction
    | cons e rest =>
      cases rest with
      | nil =>
        obtain ⟨i,j⟩ := e
        have hn : i ≠ j := hs.1 (i,j) (by simp)
        have he := graphOnes_single i j k g eps hn
        have hc := gaugeAdmissible_one_edge k g eps ha
        have hh := Nat.mul_le_mul_left (3^n) hc
        rw [← he] at hh
        omega
      | cons => simp at hl
  · cases hb : constantTerm eps es.length
    · have ht := graphOnes_exact k g eps es
      rw [hb] at ht
      change 3 * graphOnes k g eps es = 2 * graphNonzeroCount k g es at ht
      omega
    · have ht := graphOnes_complemented k g eps es hb
      omega

end ViramelisI.Quadratic
