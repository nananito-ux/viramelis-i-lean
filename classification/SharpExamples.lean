module
public import ExactSecond

@[expose] public section
namespace ViramelisI.Quadratic

def mapEdges {V W : Type} (f : V → W) (es : List (Edge V)) : List (Edge W) :=
  es.map (fun e => (f e.1,f e.2))

section
variable {V W : Type} [DecidableEq V] [DecidableEq W]

theorem edgeCount_map {f : V → W} (h : Function.Injective f) (a b : V) (es : List (Edge V)) :
    edgeCount (f a) (f b) (mapEdges f es) = edgeCount a b es := by
  unfold edgeCount mapEdges
  rw [List.countP_map]
  congr 1
  funext e
  have hh (a b : V) : f a = f b ↔ a=b := ⟨fun he => h he,congrArg f⟩
  simp [between, hh]

omit [DecidableEq V] in
theorem edgeCount_map_missing (f : V → W) (a b : W) (es : List (Edge V))
    (h : ∀ v, f v ≠ a) :
    edgeCount a b (mapEdges f es) = 0 := by
  apply List.countP_eq_zero.mpr
  intro e he hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp he
  simp [between, h] at hm

theorem neighbors_map {f : V → W} (h : Function.Injective f) (a : V) (es : List (Edge V)) :
    neighbors (f a) (mapEdges f es) = (neighbors a es).map f := by
  have hh (a b : V) : f a = f b ↔ a=b := ⟨fun he => h he,congrArg f⟩
  induction es with
  | nil => rfl
  | cons e es ih =>
    change neighbors (f a) ((f e.1,f e.2)::mapEdges f es) = _
    by_cases h1 : e.1 = a <;> by_cases h2 : e.2 = a <;>
      simp [neighbors, hh, h1, h2, ih]

theorem simple_map {f : V → W} (h : Function.Injective f) (es : List (Edge V)) (hs : SimpleEdges es) :
    SimpleEdges (mapEdges f es) := by
  constructor
  · intro e he hy
    change e ∈ es.map (fun x : Edge V => (f x.1,f x.2)) at he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact hs.1 x hx (h hy)
  · intro a b hab
    by_cases ha : ∃ v, f v = a
    · obtain ⟨a,rfl⟩ := ha
      by_cases hb : ∃ v, f v = b
      · obtain ⟨b,rfl⟩ := hb
        rw [edgeCount_map h]
        exact hs.2 a b (fun he => hab (congrArg f he))
      · rw [edgeCount_symm, edgeCount_map_missing f _ _ es (fun v hv => hb ⟨v,hv⟩)]
        omega
    · rw [edgeCount_map_missing f _ _ es (fun v hv => ha ⟨v,hv⟩)]
      omega

theorem twoCenter_map {f : V → W} (h : Function.Injective f) (i j : V) (es : List (Edge V))
    (hs : IsTwoCenter i j es) : IsTwoCenter (f i) (f j) (mapEdges f es) := by
  refine ⟨(edgeCount_map h i j es).trans hs.1, ?_, ?_⟩
  · intro a b hab hai haj hbi hbj
    by_cases ha : ∃ v, f v = a
    · obtain ⟨a,rfl⟩ := ha
      by_cases hb : ∃ v, f v = b
      · obtain ⟨b,rfl⟩ := hb
        rw [edgeCount_map h]
        exact hs.2.1 a b (fun e=>hab (congrArg f e)) (fun e=>hai (congrArg f e))
          (fun e=>haj (congrArg f e)) (fun e=>hbi (congrArg f e)) (fun e=>hbj (congrArg f e))
      · rw [edgeCount_symm, edgeCount_map_missing f _ _ es (fun v hv => hb ⟨v,hv⟩)]
    · exact edgeCount_map_missing f _ _ es (fun v hv => ha ⟨v,hv⟩)
  · intro a hai haj
    by_cases ha : ∃ v, f v = a
    · obtain ⟨a,rfl⟩ := ha
      rw [edgeCount_map h, edgeCount_map h]
      exact hs.2.2 a (fun e=>hai (congrArg f e)) (fun e=>haj (congrArg f e))
    · rw [edgeCount_symm (f i), edgeCount_symm (f j),
        edgeCount_map_missing f _ _ es (fun v hv => ha ⟨v,hv⟩),
        edgeCount_map_missing f _ _ es (fun v hv => ha ⟨v,hv⟩)]
end

theorem castLE_inj {m n : Nat} (h : m ≤ n) : Function.Injective (Fin.castLE h) := by
  intro i j hh
  exact Fin.eq_of_val_eq (congrArg (fun x : Fin n => x.val) hh)

def c4Edges : List (Edge (Fin 4)) := [(0,2),(0,3),(1,2),(1,3)]
def k24Edges : List (Edge (Fin 6)) := [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5)]

theorem c4_base_simple : SimpleEdges c4Edges := by
  unfold SimpleEdges; decide +kernel
theorem k24_base_simple : SimpleEdges k24Edges := by
  unfold SimpleEdges; decide +kernel
theorem c4_base_shape : IsTwoCenter 0 1 c4Edges := by
  unfold IsTwoCenter; decide +kernel
theorem k24_base_shape : IsTwoCenter 0 1 k24Edges := by
  unfold IsTwoCenter; decide +kernel

theorem c4_attains {n : Nat} (hn : 4 ≤ n) (k : C) (g : Option C) (eps : Bool) :
    ∃ es : List (Edge (Fin n)), SimpleEdges es ∧ es ≠ [] ∧
      27 * graphOnes k g eps es = 8 * 3^n := by
  let f := Fin.castLE hn
  let es := mapEdges f c4Edges
  have hf := castLE_inj hn
  have hs : SimpleEdges es := simple_map hf _ c4_base_simple
  refine ⟨es,hs,?_,equality_from_shape k g eps es hs ?_⟩
  · intro h
    have hh := congrArg List.length h
    change 4 = 0 at hh
    contradiction
  · refine ⟨f 0,f 1,fun h => (by decide : (0 : Fin 4) ≠ 1) (hf h),
      twoCenter_map hf _ _ _ c4_base_shape, Or.inl ?_⟩
    change (neighbors (f 0) (mapEdges f c4Edges)).length = 2
    rw [neighbors_map hf, List.length_map]
    decide +kernel

theorem k24_attains {n : Nat} (hn : 6 ≤ n) :
    ∃ es : List (Edge (Fin n)), SimpleEdges es ∧ es ≠ [] ∧ IsK24 es ∧
      243 * graphOnes 0 none false es = 80 * 3^n := by
  let f := Fin.castLE hn
  let es := mapEdges f k24Edges
  have hf := castLE_inj hn
  have hs : SimpleEdges es := simple_map hf _ k24_base_simple
  have hn : es ≠ [] := by
    intro h
    have hh := congrArg List.length h
    change 8 = 0 at hh
    contradiction
  have hshape : IsK24 es := by
    refine ⟨f 0,f 1,fun h => (by decide : (0 : Fin 6) ≠ 1) (hf h),
      twoCenter_map hf _ _ _ k24_base_shape, ?_⟩
    change (neighbors (f 0) (mapEdges f k24Edges)).length = 4
    rw [neighbors_map hf, List.length_map]
    decide +kernel
  exact ⟨es,hs,hn,hshape,(original_second_equality_iff es hs hn).mpr hshape⟩

private theorem k2_base_simple : SimpleEdges ([(0,1)] : List (Edge (Fin 2))) := by
  unfold SimpleEdges; decide +kernel

theorem one_edge_attains_oneThird {n : Nat} (hn : 2 ≤ n) :
    ∃ es : List (Edge (Fin n)), SimpleEdges es ∧ es ≠ [] ∧ ¬ IsC4 es ∧
      3 * graphOnes 0 none false es = 3^n := by
  let f := Fin.castLE hn
  let e : Edge (Fin n) := (f 0,f 1)
  have he : e.1 ≠ e.2 := fun hh => (by decide : (0 : Fin 2) ≠ 1) (castLE_inj hn hh)
  have hs : SimpleEdges [e] := simple_map (castLE_inj hn) _ k2_base_simple
  have h := graphOnes_single e.1 e.2 0 none false he
  have hC : gaugeOneEdgeCount 0 none false = 3 := by decide +kernel
  rw [hC] at h
  have hnC : ¬ IsC4 [e] := by
    rintro ⟨i,j,hij,ht,h2⟩
    have hlen := twoCenter_edge_length i j [e] hij hs.1 ht
    simp [h2] at hlen
  refine ⟨[e],hs,by simp,hnC,?_⟩
  change 3 * graphOnes 0 none false [(f 0,f 1)] = 3^n
  change 9 * graphOnes 0 none false [(f 0,f 1)] = 3^n * 3 at h
  omega

end ViramelisI.Quadratic
