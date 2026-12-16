module
public import EvenEqualityClassification

@[expose] public section
namespace ViramelisI.Quadratic

theorem original_twoCenter_count {n : Nat} (i j : Fin n) (es : List (Edge (Fin n)))
    (hij : i ≠ j) (hs : SimpleEdges es) (ht : IsTwoCenter i j es) :
    let r := (neighbors i es).length
    9 * graphOnes 0 none false es = 4 * (3^(n-r) * nonzeroSumCount r) := by
  let r := (neighbors i es).length
  have he := twoCenter_edge_length i j es hij hs.1 ht
  have hb : constantTerm false es.length = false := by simp [constantTerm, he]
  have htrace := graphOnes_exact 0 none false es
  rw [hb] at htrace
  change 3 * graphOnes 0 none false es = 2 * graphNonzeroCount 0 none es at htrace
  have hsample := twoCenter_sample_counts i j 0 none es hij hs.1 ht (simple_neighbor_nodup es hs i)
  have hz : parityScalar (square (t 0 none)) r = 0 := by
    have hh : square (t 0 none) = 0 := by decide +kernel
    simp [hh, parityScalar]
  change (if parityScalar (square (t 0 none)) r = 0 then _ else _) at hsample
  rw [hz] at hsample
  change 9 * graphNonzeroCount 0 none es = 6 * (3^(n-r) * nonzeroSumCount r) at hsample
  change 9 * graphOnes 0 none false es = 4 * (3^(n-r) * nonzeroSumCount r)
  omega

theorem original_twoCenter_four {n : Nat} (i j : Fin n) (es : List (Edge (Fin n)))
    (hij : i ≠ j) (hs : SimpleEdges es) (ht : IsTwoCenter i j es)
    (h4 : (neighbors i es).length = 4) :
    243 * graphOnes 0 none false es = 80 * 3^n := by
  have h := original_twoCenter_count i j es hij hs ht
  change 9 * graphOnes 0 none false es = 4 *
    (3^(n-(neighbors i es).length) * nonzeroSumCount (neighbors i es).length) at h
  have hc : nonzeroSumCount 4 = 60 := by decide +kernel
  rw [h4, hc] at h
  have hn := distinct_length_le n _ (simple_neighbor_nodup es hs i)
  have hpow : 3^n = 3^(n-4) * 81 := by
    calc
      3^n = 3^((n-4)+4) := congrArg (fun x => (3 : Nat)^x) (by omega)
      _ = _ := by rw [Nat.pow_add]
  omega

theorem original_twoCenter_restrict_small {n : Nat} (i j : Fin n) (es : List (Edge (Fin n)))
    (hij : i ≠ j) (hs : SimpleEdges es) (ht : IsTwoCenter i j es)
    (hpos : 0 < (neighbors i es).length)
    (hsmall : 243 * graphOnes 0 none false es ≤ 80 * 3^n) :
    (neighbors i es).length = 2 ∨ (neighbors i es).length = 4 := by
  let r := (neighbors i es).length
  change r = 2 ∨ r = 4
  by_cases h2 : r = 2
  · exact Or.inl h2
  by_cases h4 : r = 4
  · exact Or.inr h4
  have hh := original_twoCenter_count i j es hij hs ht
  change 9 * graphOnes 0 none false es = 4 * (3^(n-r) * nonzeroSumCount r) at hh
  have hr : r ≤ n := distinct_length_le n _ (simple_neighbor_nodup es hs i)
  have hp : 0 < 3^(n-r) := Nat.pow_pos (by decide)
  have hf := Nat.mul_lt_mul_of_pos_left (nonzeroSumCount_above_second r hpos h2 h4) hp
  rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 20, Nat.mul_assoc, ← Nat.pow_add,
    Nat.sub_add_cancel hr] at hf
  rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 27, Nat.mul_assoc] at hf
  omega

end ViramelisI.Quadratic
