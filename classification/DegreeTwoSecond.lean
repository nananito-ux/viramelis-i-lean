module
public import OddEquality

@[expose] public section
namespace ViramelisI.Quadratic

def mergedRestricted {n : Nat} (v i j : Fin n) (d : K)
    (es : List (Edge (Fin n))) : HQuad n :=
  HQuad.linearGraph d (fun w => maskedBasis v (mergeVertex i j w)) es

theorem mergedRestricted_eval {n : Nat} (v i j : Fin n) (d : K)
    (es : List (Edge (Fin n))) (x : Fin n → K) :
    (mergedRestricted v i j d es).eval x =
      weightedGraph d (vertexUpdate v 0 x) (mergeEdges i j es) := by
  simp only [mergedRestricted, HQuad.eval_linearGraph, linearValue_maskedBasis,
    mergeEdges, weightedGraph_of_map, Function.comp_def]

theorem merge_mask_comm {n : Nat} (v i j : Fin n) (hi : v ≠ i) (hj : v ≠ j) (x : Fin n → K) :
    (vertexUpdate v 0 x) ∘ mergeVertex i j = vertexUpdate v 0 (x ∘ mergeVertex i j) := by
  funext w
  simp only [Function.comp_def, vertexUpdate, merge_preimage_other i j _ v hi hj]

theorem roleSet_merge {n : Nat} (i j : Fin n) (u : Fin n → C) :
    roleSet j (u i) u = u ∘ mergeVertex i j := by
  funext w
  by_cases h : w = j <;> simp [roleSet, mergeVertex, h]

private theorem labelTotal_two_eq {n : Nat} (i j : Fin n) (u : Fin n → C) :
    labelTotal [i,j] u 0 = 0 ↔ u i = u j := by
  change add (add 0 (z 0 (u j))) (z 0 (u i)) = 0 ↔ _
  have hx : ∀ a b : C, add (add 0 (z 0 b)) (z 0 a) = 0 ↔ a=b := by decide +kernel
  exact hx _ _

private theorem fiber_extra (b c : K) :
    2 * (b != 0).toNat + (if b = 0 then 3 * (c != 0).toNat else 0) ≤ fiberCount 0 b c := by
  revert b c; decide +kernel

theorem roleMass_diagonal {n : Nat} (i j : Fin n) (hij : i ≠ j) (f : (Fin n → C) → Nat) :
    3 * roleMass n (fun u => if u i = u j then f u else 0) =
      roleMass n (fun u => f (roleSet j (u i) u)) := by
  let F (u : Fin n → C) := if u i = u j then f u else 0
  have hm := roleMass_coordinate j F
  have h (u : Fin n → C) :
      F (roleSet j 0 u) + F (roleSet j 1 u) + F (roleSet j 2 u) = f (roleSet j (u i) u) := by
    have hu : ∀ a : C, a = 0 ∨ a = 1 ∨ a = 2 := by decide +kernel
    rcases hu (u i) with h0 | h1 | h2
    · simp [F, roleSet, hij, h0]
    · simp [F, roleSet, hij, h1]
    · simp [F, roleSet, hij, h2]
  rw [roleMass_congr n h] at hm
  exact hm.symm

private theorem count_original_degree2_residual {n : Nat} (v i j : Fin n)
    (es : List (Edge (Fin n))) (hs : SimpleEdges es) (hn : neighbors v es = [i,j])
    (hij : i ≠ j) (hi : v ≠ i) (hj : v ≠ j) :
    4 * 3^n + 3 * (mergedRestricted v i j 0 es).mass ≤ 9 * graphNonzeroCount 0 none es := by
  let P (u : Fin n → C) := graphFiber v 0 none es u
  let f (u : Fin n → C) := ((P u).constant != 0).toNat
  let s (u : Fin n → C) := (labelTotal [i,j] u 0 != 0).toNat
  let F (u : Fin n → C) := if u i = u j then f u else 0
  have hpoint (u : Fin n → C) : 2 * s u + 3 * F u ≤ (P u).nonzeroCount := by
    have hq : (P u).quadratic = 0 := (graphFiber_even v 0 none es hs.1 (by simp [hn]) u).1
    have hl : (P u).linear = labelTotal [i,j] u 0 := by
      simpa only [hn] using (graphFiber_even v 0 none es hs.1 (by simp [hn]) u).2
    have hc : (P u).nonzeroCount = fiberCount (P u).quadratic (P u).linear (P u).constant :=
      fiberCount_eq ..
    rw [hc, hq, hl]
    have hh := fiber_extra (labelTotal [i,j] u 0) (P u).constant
    change 2 * (labelTotal [i,j] u 0 != 0).toNat + 3 * (if u i = u j then f u else 0) ≤ _
    by_cases h : u i = u j
    · have hL := (labelTotal_two_eq i j u).mpr h
      simpa [h, hL, f] using hh
    · have hL : labelTotal [i,j] u 0 ≠ 0 := fun hL => h ((labelTotal_two_eq i j u).mp hL)
      simpa [h, hL, f] using hh
  have hmass := roleMass_le n _ _ hpoint
  rw [roleMass_add, roleMass_mul, roleMass_mul] at hmass
  change 2 * roleMass n s + 3 * roleMass n F ≤ roleMass n (fun u => (graphFiber v 0 none es u).nonzeroCount) at hmass
  rw [mass_graphFiber, roleMass_diagonal i j hij f] at hmass
  have hs' : 3 * roleMass n s = 2 * 3^n := by
    have hh := roleMass_labelTotal n [i,j] (by simp [hij]) 0 (fun x => (x != 0).toNat)
    simp only [List.length_cons, toNat_sum_count] at hh
    change roleMass n s = (3^(n-2) * nonzeroSumCount 2) at hh
    rw [hh, show nonzeroSumCount 2 = 6 by decide +kernel]
    have hlen : 2 ≤ n := distinct_length_le n [i,j] (by simp [hij])
    have hpow : 3^n = 3^(n-2) * 9 := by
      calc
        3^n = 3^((n-2)+2) := congrArg (fun t => (3 : Nat)^t) (by omega)
        _ = _ := by rw [Nat.pow_add]
    omega
  have hset (u : Fin n → C) : f (roleSet j (u i) u) =
      ((mergedRestricted v i j 0 es).eval (fun w => z 0 (u w)) != 0).toNat := by
    have h0 : square (t 0 none) = 0 := by decide +kernel
    simp only [f, P, graphFiber, roleSet_merge i j, mergedRestricted_eval, h0,
      mergeEdges, weightedGraph_of_map, merge_mask_comm v i j hi hj]
    rw [← vertexCoeffs_at, quad_at_zero]
    rfl
  rw [roleMass_congr n hset, mass_grounded] at hmass
  omega

theorem degree_two_under_second_has_two_centers {n : Nat} (v i j : Fin n)
    (es : List (Edge (Fin n))) (hs : SimpleEdges es) (hn : neighbors v es = [i,j])
    (hij : i ≠ j) (hi : v ≠ i) (hj : v ≠ j)
    (h : 243 * graphOnes 0 none false es ≤ 80 * 3^n) :
    IsTwoCenter i j es := by
  have hC : constantTerm false es.length = false := by
    cases hb : constantTerm false es.length
    · rfl
    · have hp := graphOnes_complemented 0 none false es hb
      have hn : 0 < 3^n := Nat.pow_pos (by decide)
      omega
  have ht := graphOnes_exact 0 none false es
  rw [hC] at ht
  change 3 * graphOnes 0 none false es = 2 * graphNonzeroCount 0 none es at ht
  let p := mergedRestricted v i j 0 es
  have hcount := count_original_degree2_residual v i j es hs hn hij hi hj
  change 4 * 3^n + 3 * p.mass ≤ 9 * graphNonzeroCount 0 none es at hcount
  have hz : p.mass = 0 := by
    by_cases hz : p.mass = 0
    · exact hz
    · have hl := HQuad.mass_positive_lower p (by omega)
      have hn : 0 < 3^n := Nat.pow_pos (by decide)
      omega
  apply merge_zero_two_center 0 i j es hij hs.1 hs.2
  intro u
  have hm := HQuad.eval_all_of_mass_zero p hz u
  change (mergedRestricted v i j 0 es).eval u = 0 at hm
  rw [mergedRestricted_eval, mergeEdges, weightedGraph_of_map, merge_mask_comm v i j hi hj] at hm
  rw [mergeEdges, weightedGraph_of_map]
  let P := vertexCoeffs v 0 (u ∘ mergeVertex i j) es
  have hq : P.quadratic = 0 := by
    have hh := vertexCoeffs_quadratic v 0 (u ∘ mergeVertex i j) es hs.1
    change P.quadratic = _ at hh
    rwa [ite_self] at hh
  have hl : P.linear = 0 := by
    change (vertexCoeffs v 0 (u ∘ mergeVertex i j) es).linear = 0
    rw [vertexCoeffs_linear v _ _ es hs.1, hn]
    simp [mergeVertex, hij, zero_add, add_self]
  have hc : P.constant = 0 := by
    rw [← vertexCoeffs_at, quad_at_zero] at hm
    exact hm
  have hup : vertexUpdate v ((u ∘ mergeVertex i j) v) (u ∘ mergeVertex i j) = u ∘ mergeVertex i j := by
    funext w
    by_cases hw : w = v <;> simp [vertexUpdate, hw]
  have he := vertexCoeffs_at v 0 ((u ∘ mergeVertex i j) v) (u ∘ mergeVertex i j) es
  rw [hup] at he
  rw [← he]
  change add P.constant (add (mul P.linear _) (mul P.quadratic (square _))) = 0
  rw [hc, hl, hq]
  exact QuadCoeffs.zero_at _

end ViramelisI.Quadratic
