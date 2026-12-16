module
public import SquareFreePulse

@[expose] public section
namespace ViramelisI.Quadratic

private theorem target_even_edges {n : Nat} (es : List (Edge (Fin n)))
    (h : 243 * graphOnes 0 none false es ≤ 80 * 3^n) : es.length % 2 = 0 := by
  by_cases hh : es.length % 2 = 0
  · exact hh
  · have hb : constantTerm false es.length = true := by
      have h1 : es.length % 2 = 1 := by omega
      simp [constantTerm, h1]
    have hn : 0 < 3^n := Nat.pow_pos (by decide)
    have hh := graphOnes_complemented 0 none false es hb
    omega

private theorem sat_ne_impossible {n : Nat} (v : Fin n) (es : List (Edge (Fin n)))
    (hs : SimpleEdges es) (hd : (neighbors v es).length = 4)
    (ht : 243 * graphOnes 0 none false es ≤ 80 * 3^n)
    (u : Fin n → K) (hu : ∀ w, u w ≠ 0)
    (hm : weightedGraph 0 u es = mul (neighborLinear (neighbors v es) u) (u v))
    (hne : neighborLinear (neighbors v es) u ≠ 0) : False := by
  let zeta (w : Fin n) := Classical.choose (z_surj_nonzero 0 (u w) (hu w))
  have hz : (fun w => z 0 (zeta w)) = u :=
    funext (fun w => Classical.choose_spec (z_surj_nonzero 0 (u w) (hu w)))
  let P := vertexCoeffs v 0 u es
  have h0 : square (t 0 none) = 0 := by decide +kernel
  have H := (original_degree_four_saturation v es hs.1 (simple_neighbor_nodup es hs v) hd ht).2 zeta
  unfold graphFiber at H
  rw [h0, hz] at H
  have Hq : P.quadratic = 0 := by
    have hh := vertexCoeffs_quadratic v 0 u es hs.1
    change P.quadratic = _ at hh
    rwa [ite_self] at hh
  have Hl : P.linear = neighborLinear (neighbors v es) u := vertexCoeffs_linear v 0 u es hs.1
  have hp := vertexCoeffs_at v 0 (u v) u es
  have hup : vertexUpdate v (u v) u = u := by
    funext w
    by_cases hw : w = v <;> simp [vertexUpdate, hw]
  rw [hup, hm, ← Hl] at hp
  change P.at (u v) = mul P.linear (u v) at hp
  have hc : P.constant = 0 := by
    have hd : ∀ a b x : K, (QuadCoeffs.mk a b 0).at x = mul b x → a = 0 := by decide +kernel
    have hp' : (QuadCoeffs.mk P.constant P.linear P.quadratic).at (u v) = _ := hp
    rw [Hq] at hp'
    exact hd _ _ _ hp'
  exact hne (Hl.symm.trans (H.mpr hc))

private def shift2 {n : Nat} (i j : Fin n) (a b : K) : Fin n → K :=
  plusLabels (fun _ => 1) (plusLabels (pulse i a) (pulse j b))
private def shift3 {n : Nat} (i j k : Fin n) : Fin n → K :=
  plusLabels (fun _ => 1) (plusLabels (pulse i 2) (plusLabels (pulse j 2) (pulse k 3)))

private theorem neighborLinear_plus {n : Nat} (l : List (Fin n)) (x y : Fin n → K) :
    neighborLinear l (plusLabels x y) = add (neighborLinear l x) (neighborLinear l y) :=
  neighborLinear_add l x y

private theorem sat_triangle_free {n : Nat} (v i j : Fin n) (es : List (Edge (Fin n)))
    (hs : SimpleEdges es) (hV : v ≠ i) (hJ : v ≠ j) (hij : i ≠ j)
    (he : es.length % 2 = 0) (hD : ∀ z, (neighbors z es).length % 2 = 0)
    (hd : (neighbors v es).length = 4)
    (ht : 243 * graphOnes 0 none false es ≤ 80 * 3^n)
    (hvi : edgeCount v i es = 1) (hvj : edgeCount v j es = 1) (hij' : edgeCount i j es = 1) : False := by
  let u := shift2 i j 2 3
  have hn (w : Fin n) : u w ≠ 0 := by
    by_cases hi : w = i
    · simp [u, shift2, plusLabels, pulse, hi, hij, add_zero]; decide
    · by_cases hj : w = j
      · simp [u, shift2, plusLabels, pulse, hj, Ne.symm hij]; decide
      · simp [u, shift2, plusLabels, pulse, hi, hj, add_zero]
  have hv : u v = 1 := by simp [u, shift2, plusLabels, pulse, hV, hJ, add_zero]
  have hq : weightedGraph 0 u es = 1 := by
    simp only [u, shift2, squareFree_add, cross_add_right, squareFree_one,
      pulse_zero_graph _ _ _ hs.1, cross_pulse_pulse es i j hij, cross_one_pulse _ _ _ hs.1,
      he, hD, hij', parityScalar]
    decide +kernel
  have ha : neighborLinear (neighbors v es) u = 1 := by
    simp only [u, shift2, neighborLinear_plus, neighborLinear_one, neighborLinear_pulse _ _ _ _ hs.1,
      hD, hvi, hvj, parityScalar]
    decide +kernel
  apply sat_ne_impossible v es hs hd ht u hn
  · rw [hq,ha,hv]; decide
  · rw [ha]; decide

theorem all_degree_four_impossible {n : Nat} (es : List (Edge (Fin n)))
    (hs : SimpleEdges es) (hne : es ≠ [])
    (hD : ∀ v, 0 < (neighbors v es).length → (neighbors v es).length = 4)
    (ht : 243 * graphOnes 0 none false es ≤ 80 * 3^n) : False := by
  have he := target_even_edges es ht
  have hD' (v : Fin n) : (neighbors v es).length % 2 = 0 := by
    by_cases hz : (neighbors v es).length = 0
    · simp [hz]
    · rw [hD v (by omega)]
  obtain ⟨e,hm⟩ : ∃ e, e ∈ es := by
    cases es with
    | nil => contradiction
    | cons e _ => exact ⟨e,List.mem_cons_self⟩
  let i := e.1
  have hi : (neighbors i es).length = 4 := hD i (degree_positive_mem hm).1
  obtain ⟨v,j,k,hvj,hvk,hjk,hvm,hjm,hkm⟩ :
      ∃ v j k, v ≠ j ∧ v ≠ k ∧ j ≠ k ∧ v ∈ neighbors i es ∧ j ∈ neighbors i es ∧ k ∈ neighbors i es := by
    have hnd := simple_neighbor_nodup es hs i
    cases hx : neighbors i es with
    | nil => simp [hx] at hi
    | cons v l =>
      cases l with
      | nil => simp [hx] at hi
      | cons j l =>
        cases l with
        | nil => simp [hx] at hi
        | cons k l =>
          have hh : (v :: j :: k :: l).Nodup := by simpa [hx] using hnd
          have hvl := (List.nodup_cons.mp hh).1
          have hjl := (List.nodup_cons.mp (List.nodup_cons.mp hh).2).1
          exact ⟨v,j,k,fun h => hvl (by simp [h]),fun h => hvl (by simp [h]),
            fun h => hjl (by simp [h]),by simp,by simp,by simp⟩
  have edge_pos (w : Fin n) (hw : w ∈ neighbors i es) : edgeCount i w es = 1 :=
    edgeCount_eq_one_of_neighbor es i w hs hw
  have ne_of_edge (w : Fin n) (hw : edgeCount i w es = 1) : i ≠ w := by
    intro h
    subst w
    rw [loopless_self_count i es hs.1] at hw
    contradiction
  have neighbors_positive (w : Fin n) (hw : edgeCount i w es = 1) :
      0 < (neighbors w es).length := by
    have hh := neighbor_count w i es hs.1
    rw [edgeCount_symm w i, hw] at hh
    cases hx : neighbors w es
    · simp [hx] at hh
    · simp
  have hiv := edge_pos v hvm
  have hij := edge_pos j hjm
  have hik := edge_pos k hkm
  have hiv' := ne_of_edge v hiv
  have hij' := ne_of_edge j hij
  have hik' := ne_of_edge k hik
  have hdv := hD v (neighbors_positive v hiv)
  have no_edges_between (y z : Fin n) (hyz : y ≠ z)
      (hy : edgeCount i y es = 1) (hz : edgeCount i z es = 1) : edgeCount y z es = 0 := by
    have hle := hs.2 y z hyz
    by_cases h : edgeCount y z es = 1
    · exact (sat_triangle_free i y z es hs (ne_of_edge y hy) (ne_of_edge z hz) hyz
        he hD' hi ht hy hz h).elim
    · omega
  have hvj' := no_edges_between v j hvj hiv hij
  have hvk' := no_edges_between v k hvk hiv hik
  have hjk' := no_edges_between j k hjk hij hik
  have hvi : edgeCount v i es = 1 := (edgeCount_symm v i es).trans hiv
  let u := shift3 i j k
  have hn (w : Fin n) : u w ≠ 0 := by
    by_cases hi : w = i
    · simp [u, shift3, plusLabels, pulse, hi, hij', hik', add_zero]; decide
    · by_cases hj : w = j
      · simp [u, shift3, plusLabels, pulse, hj, Ne.symm hij', hjk, add_zero]; decide
      · by_cases hk : w = k
        · simp [u, shift3, plusLabels, pulse, hk, Ne.symm hik', Ne.symm hjk]; decide
        · simp [u, shift3, plusLabels, pulse, hi, hj, hk, add_zero]
  have hv : u v = 1 := by simp [u, shift3, plusLabels, pulse, Ne.symm hiv', hvj, hvk, add_zero]
  have hq : weightedGraph 0 u es = 2 := by
    simp only [u, shift3, squareFree_add, cross_add_right, squareFree_one,
      pulse_zero_graph _ _ _ hs.1, cross_pulse_pulse es i j hij',
      cross_pulse_pulse es i k hik', cross_pulse_pulse es j k hjk, cross_one_pulse _ _ _ hs.1,
      he, hD', hij, hik, hjk', parityScalar]
    decide +kernel
  have ha : neighborLinear (neighbors v es) u = 2 := by
    simp only [u, shift3, neighborLinear_plus, neighborLinear_one, neighborLinear_pulse _ _ _ _ hs.1,
      hD', hvi, hvj', hvk', parityScalar]
    decide +kernel
  apply sat_ne_impossible v es hs hdv ht u hn
  · rw [hq,ha,hv]; decide
  · rw [ha]; decide

end ViramelisI.Quadratic
