module
public import GraphProbes
public import ArbitraryEvenVertex

@[expose] public section
namespace ViramelisI.Quadratic

def mergeVertex {V : Type} [DecidableEq V] (i j x : V) : V := if x = j then i else x

def mergeEdges {V : Type} [DecidableEq V] (i j : V) (es : List (Edge V)) : List (Edge V) :=
  es.map (fun e => (mergeVertex i j e.1, mergeVertex i j e.2))

theorem merge_preimage_base {V : Type} [DecidableEq V] (i j x : V) :
    mergeVertex i j x = i ↔ x = i ∨ x = j := by
  by_cases h : x = j <;> simp [mergeVertex, h]

theorem merge_preimage_other {V : Type} [DecidableEq V] (i j x a : V)
    (hai : a ≠ i) (haj : a ≠ j) :
    mergeVertex i j x = a ↔ x = a := by
  by_cases h : x = j
  · subst x
    simp [mergeVertex, Ne.symm hai, Ne.symm haj]
  · simp [mergeVertex, h]

theorem z_surj_nonzero (k : C) (x : K) (h : x ≠ 0) : ∃ c : C, z k c = x := by
  revert k x; decide +kernel

/-- At equality, identifying the two neighbors makes the entire merged graph
    polynomial vanish, including at assignments with zero coordinates. -/
theorem merge_zero_of_even_equality {n : Nat} (v i j : Fin n) (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hn : neighbors v es = [i,j]) (hij : i ≠ j)
    (heq : 4 * 3^n = 9 * graphNonzeroCount k g es) :
    ∀ x : Fin n → K, weightedGraph (square (t k g)) x (mergeEdges i j es) = 0 := by
  have hs : (neighbors v es).Nodup := by simp [hn, hij]
  have he : (neighbors v es).length % 2 = 0 := by simp [hn]
  have hd : 2 ≤ (neighbors v es).length := by simp [hn]
  have hsat := (graphNonzeroCount_even_equality v k g es hloop hs he hd heq).2
  have hz (x : Fin n → K) (hx : ∀ w, x w ≠ 0) :
      weightedGraph (square (t k g)) x (mergeEdges i j es) = 0 := by
    let u (w : Fin n) := Classical.choose (z_surj_nonzero k (x (mergeVertex i j w)) (hx _))
    have hu (w : Fin n) : z k (u w) = x (mergeVertex i j w) :=
      Classical.choose_spec (z_surj_nonzero k (x (mergeVertex i j w)) (hx _))
    let p := graphFiber v k g es u
    have hl : p.linear = 0 := by
      change (vertexCoeffs v (square (t k g)) (fun w => z k (u w)) es).linear = 0
      rw [vertexCoeffs_linear v _ _ es hloop, hn]
      simp [hu, mergeVertex, hij, zero_add, add_self]
    have hc : p.constant = 0 := (hsat u).mpr hl
    have hq : p.quadratic = 0 := (graphFiber_even v k g es hloop he u).1
    have hmid := vertexCoeffs_at v (square (t k g)) (z k (u v)) (fun w => z k (u w)) es
    have hup : vertexUpdate v (z k (u v)) (fun w => z k (u w)) =
        (fun w => z k (u w)) := by
      funext w
      by_cases hw : w = v <;> simp [vertexUpdate, hw]
    rw [hup] at hmid
    change p.at _ = _ at hmid
    unfold mergeEdges
    rw [weightedGraph_of_map]
    have heval : (fun w => z k (u w)) = x ∘ mergeVertex i j := funext hu
    rw [← heval, ← hmid]
    change add p.constant (add (mul p.linear _) (mul p.quadratic (square _))) = 0
    rw [hc, hl, hq]
    exact QuadCoeffs.zero_at _
  intro x
  apply weightedGraph_vanishes_of_coverage _ _ hz (List.ofFn (fun w : Fin n => w)) x
  intro w hw
  exact (hw (List.mem_ofFn.mpr ⟨w,rfl⟩)).elim

section
variable {V : Type} [DecidableEq V]

def edgeCount (v w : V) (es : List (Edge V)) : Nat := es.countP (between v w)

theorem edgeCount_symm (v w : V) (es : List (Edge V)) :
    edgeCount v w es = edgeCount w v es := by
  unfold edgeCount
  congr 1
  funext e
  simp [between, or_comm]

theorem merge_count_outside (i j a b : V) (es : List (Edge V))
    (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) :
    edgeCount a b (mergeEdges i j es) = edgeCount a b es := by
  unfold edgeCount mergeEdges
  rw [List.countP_map]
  congr 1
  funext e
  simp [between, merge_preimage_other i j _ a hai haj,
    merge_preimage_other i j _ b hbi hbj]

private theorem disjoint_count {W : Type} (l : List W) (p q : W → Bool)
    (h : ∀ x, (p x && q x) = false) :
    l.countP (fun x => p x || q x) = l.countP p + l.countP q := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a
    simp only [List.countP_cons, ih]
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem merge_count_twin (i j a : V) (es : List (Edge V))
    (hij : i ≠ j) (hai : a ≠ i) (haj : a ≠ j) :
    edgeCount i a (mergeEdges i j es) = edgeCount i a es + edgeCount j a es := by
  unfold edgeCount mergeEdges
  rw [List.countP_map, ← disjoint_count]
  · congr 1
    funext e
    simp only [Function.comp_def, between, merge_preimage_base,
      merge_preimage_other i j _ a hai haj, ← Bool.decide_or]
    congr 1
    apply propext
    constructor <;> intro hh
    · rcases hh with ⟨hi | hj, ha⟩ | ⟨ha, hi | hj⟩
      · exact Or.inl (Or.inl ⟨hi, ha⟩)
      · exact Or.inr (Or.inl ⟨hj, ha⟩)
      · exact Or.inl (Or.inr ⟨ha, hi⟩)
      · exact Or.inr (Or.inr ⟨ha, hj⟩)
    · rcases hh with (⟨hi, ha⟩ | ⟨ha, hi⟩) | (⟨hj, ha⟩ | ⟨ha, hj⟩)
      · exact Or.inl ⟨Or.inl hi, ha⟩
      · exact Or.inr ⟨ha, Or.inl hi⟩
      · exact Or.inl ⟨Or.inr hj, ha⟩
      · exact Or.inr ⟨ha, Or.inr hj⟩
  · intro e
    simp only [between, ← Bool.decide_and, decide_eq_false_iff_not]
    rintro ⟨(⟨hi, ha⟩ | ⟨ha, hi⟩), (⟨hj, hb⟩ | ⟨hb, hj⟩)⟩
    · exact hij (hi.symm.trans hj)
    · exact hai (hb.symm.trans hi)
    · exact hai (hb.symm.trans hi)
    · exact hij (hi.symm.trans hj)

/-- From vanishing after merging, a simple graph has no outside edges and shares outside neighbors. -/
theorem merge_zero_mixed_structure (d : K) (i j : V) (es : List (Edge V))
    (hij : i ≠ j) (hs : ∀ a b, a ≠ b → edgeCount a b es ≤ 1)
    (hz : ∀ u : V → K, weightedGraph d u (mergeEdges i j es) = 0) :
    (∀ a b, a ≠ b → a ≠ i → a ≠ j → b ≠ i → b ≠ j → edgeCount a b es = 0) ∧
    (∀ a, a ≠ i → a ≠ j → edgeCount i a es = edgeCount j a es) := by
  constructor
  · intro a b hab hai haj hbi hbj
    have h := mixed_even_if_zero d a b hab (mergeEdges i j es) hz
    change edgeCount a b (mergeEdges i j es) % 2 = 0 at h
    rw [merge_count_outside i j a b es hai haj hbi hbj] at h
    have ha := hs a b hab
    omega
  · intro a hai haj
    have h := mixed_even_if_zero d i a (Ne.symm hai) (mergeEdges i j es) hz
    change edgeCount i a (mergeEdges i j es) % 2 = 0 at h
    rw [merge_count_twin i j a es hij hai haj] at h
    have hi := hs i a (Ne.symm hai)
    have hj := hs j a (Ne.symm haj)
    omega
theorem neighbor_count (v a : V) (es : List (Edge V)) (h : ∀ e ∈ es, e.1 ≠ e.2) :
    (neighbors v es).count a = edgeCount v a es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have he := h e (by simp)
    by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v
    · exact (he (h1.trans h2.symm)).elim
    · by_cases ha : e.2 = a
      · simp [neighbors, h1, ha, edgeCount, between, hr]
      · simp [neighbors, h1, h2, ha, edgeCount, between, hr]
    · by_cases ha : e.1 = a
      · have hv : a ≠ v := fun hv => h1 (ha.trans hv)
        simp [neighbors, h2, ha, hv, edgeCount, between, hr]
      · simp [neighbors, h1, h2, ha, edgeCount, between, hr]
    · simp [neighbors, h1, h2, edgeCount, between, hr]

theorem loopless_self_count (v : V) (es : List (Edge V)) (h : ∀ e ∈ es, e.1 ≠ e.2) :
    edgeCount v v es = 0 := by
  apply List.countP_eq_zero.mpr
  intro e he hm
  have hh : e.1 = v ∧ e.2 = v := by simpa [between] using hm
  exact h e he (hh.1.trans hh.2.symm)

theorem twin_degrees (i j : V) (es : List (Edge V)) (hij : i ≠ j)
    (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (ht : ∀ a, a ≠ i → a ≠ j → edgeCount i a es = edgeCount j a es) :
    (neighbors i es).length = (neighbors j es).length := by
  let swap (a : V) := if a = j then i else a
  have hp : (neighbors i es).map swap |>.Perm (neighbors j es) := by
    apply List.perm_iff_count.mpr
    intro a
    simp only [List.count_eq_countP, List.countP_map]
    by_cases hai : a = i
    · subst a
      have hh : List.countP (fun x => swap x == i) (neighbors i es) =
          List.countP (fun x => x == j) (neighbors i es) := by
        apply List.countP_congr
        intro x hx
        have hxi : x ≠ i := by
          intro h
          subst x
          have hg := neighbor_count i i es hloop
          rw [loopless_self_count i es hloop] at hg
          exact (List.count_eq_zero.mp hg) hx
        simp [swap, hxi]
      simp only [Function.comp_def, hh]
      rw [← List.count_eq_countP, ← List.count_eq_countP,
        neighbor_count i j es hloop, neighbor_count j i es hloop, edgeCount_symm i j]
    · by_cases haj : a = j
      · subst a
        have hh : List.countP (fun x => swap x == j) (neighbors i es) = 0 := by
          apply List.countP_eq_zero.mpr
          intro x _; by_cases hx : x = j <;> simp [swap, hx, hij]
        simp only [Function.comp_def, hh, ← List.count_eq_countP, neighbor_count j j es hloop,
          loopless_self_count j es hloop]
      · have hh : List.countP (fun x => swap x == a) (neighbors i es) =
          List.countP (fun x => x == a) (neighbors i es) := by
          apply List.countP_congr
          intro x _
          by_cases h : x = j
          · subst x
            simp [swap, Ne.symm hai, Ne.symm haj]
          · simp [swap, h]
        simp only [Function.comp_def, hh, ← List.count_eq_countP, neighbor_count _ _ es hloop]
        exact ht a hai haj
  simpa only [List.length_map] using hp.length_eq

theorem loopless_singleton (d : K) (v : V) (es : List (Edge V)) (h : ∀ e ∈ es, e.1 ≠ e.2) :
    weightedGraph d (onOne v) es = parityScalar d (neighbors v es).length := by
  rw [singleton_coefficient, neighbors_length]
  have hl : es.countP (isLoopAt v) = 0 := by
    apply List.countP_eq_zero.mpr
    intro e he hm
    have hh : e.1 = v ∧ e.2 = v := by simpa [isLoopAt] using hm
    exact h e he (hh.1.trans hh.2.symm)
  have hc : es.countP (isCutAt v) = es.countP (meets v) := by
    apply List.countP_congr
    intro e he
    by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v
    · exact (h e he (h1.trans h2.symm)).elim
    · simp [isCutAt, meets, h1, h2]
    · simp [isCutAt, meets, h1, h2]
    · simp [isCutAt, meets, h1, h2]
  rw [hl, hc]
  exact zero_add _

theorem merge_zero_between_centers (d : K) (i j : V) (es : List (Edge V))
    (hij : i ≠ j) (hloop : ∀ e ∈ es, e.1 ≠ e.2) (hs : ∀ a b, a ≠ b → edgeCount a b es ≤ 1)
    (hz : ∀ u : V → K, weightedGraph d u (mergeEdges i j es) = 0) :
    edgeCount i j es = 0 := by
  have ht := (merge_zero_mixed_structure d i j es hij hs hz).2
  have hd := twin_degrees i j es hij hloop ht
  have hp : weightedGraph d (onPair i j) es = 0 := by
    have h := hz (onOne i)
    unfold mergeEdges at h
    rw [weightedGraph_of_map] at h
    have hh : onOne i ∘ mergeVertex i j = onPair i j := by
      funext x
      simp only [Function.comp_def, onOne, onPair, merge_preimage_base]
    rw [hh] at h
    exact h
  have hm := mixed_coefficient d i j hij es
  rw [hp, loopless_singleton d i es hloop, loopless_singleton d j es hloop, hd, add_self,
      zero_add] at hm
  change (0 : K) = parityScalar 1 (edgeCount i j es) at hm
  have h₁ := hs i j hij
  unfold parityScalar at hm
  split at hm
  · contradiction
  · omega

/-- Adjacency description of a complete bipartite graph with two centers, and isolates.
    The number of leaves is not constrained by this structural statement. -/
def IsTwoCenter {V : Type} [DecidableEq V] (i j : V) (es : List (Edge V)) : Prop :=
  edgeCount i j es = 0 ∧
  (∀ a b, a ≠ b → a ≠ i → a ≠ j → b ≠ i → b ≠ j → edgeCount a b es = 0) ∧
  (∀ a, a ≠ i → a ≠ j → edgeCount i a es = edgeCount j a es)

theorem merge_zero_two_center (d : K) (i j : V) (es : List (Edge V))
    (hij : i ≠ j) (hloop : ∀ e ∈ es, e.1 ≠ e.2) (hs : ∀ a b, a ≠ b → edgeCount a b es ≤ 1)
    (hz : ∀ u : V → K, weightedGraph d u (mergeEdges i j es) = 0) :
    IsTwoCenter i j es :=
  ⟨merge_zero_between_centers d i j es hij hloop hs hz, merge_zero_mixed_structure d i j es hij hs hz⟩

end

theorem even_equality_two_center {n : Nat} (v i j : Fin n) (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hs : ∀ a b, a ≠ b → edgeCount a b es ≤ 1)
    (hn : neighbors v es = [i,j]) (hij : i ≠ j)
    (heq : 4 * 3^n = 9 * graphNonzeroCount k g es) :
    IsTwoCenter i j es :=
  merge_zero_two_center (square (t k g)) i j es hij hloop hs
    (merge_zero_of_even_equality v i j k g es hloop hn hij heq)

end ViramelisI.Quadratic
