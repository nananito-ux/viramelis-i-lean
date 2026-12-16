module
public import ArbitraryEvenVertex

@[expose] public section
namespace ViramelisI.Quadratic

theorem fiber_zero_gauge_lower {n : Nat} (v : Fin n) (k : C)
    (es : List (Edge (Fin n))) (hloop : ∀ e ∈ es, e.1 ≠ e.2) (u : Fin n → C) :
    2 * (labelTotal (neighbors v es) u k != 0).toNat ≤ (graphFiber v k none es u).nonzeroCount := by
  let p := graphFiber v k none es u
  have hd : square (t k none) = 0 := by
    revert k; decide +kernel
  have hq : p.quadratic = 0 := by
    unfold p graphFiber
    rw [vertexCoeffs_quadratic v _ _ es hloop, hd]
    split <;> rfl
  have hl : p.linear = labelTotal (neighbors v es) u k := vertexCoeffs_linear v _ _ es hloop
  have hf : p.nonzeroCount = fiberCount p.quadratic p.linear p.constant := fiberCount_eq ..
  rw [hf, hq, hl]
  generalize labelTotal (neighbors v es) u k = b
  generalize p.constant = c
  revert b c
  decide +kernel

theorem zero_gauge_histogram {n : Nat} (v : Fin n) (k : C)
    (es : List (Edge (Fin n))) (hloop : ∀ e ∈ es, e.1 ≠ e.2) (hs : (neighbors v es).Nodup) :
    let r := (neighbors v es).length
    2 * (3^(n-r) * nonzeroSumCount r) ≤ 3 * graphNonzeroCount k none es := by
  have h := roleMass_le n _ _ (fiber_zero_gauge_lower v k es hloop)
  rw [mass_graphFiber, roleMass_mul, mass_neighbor_nonzero v k es hs] at h
  exact h

theorem nonzeroSumCount_above_second (r : Nat) (hr : 0 < r) (h2 : r ≠ 2) (h4 : r ≠ 4) :
    20 * 3^r < 27 * nonzeroSumCount r := by
  by_cases hh : 5 ≤ r
  · obtain ⟨j, rfl⟩ : ∃ j, r = j+2 := ⟨r-2, by omega⟩
    have h1 := nonzeroSumCount_succ j
    have hz := nonzeroSumCount_succ (j+1)
    have hprev := nonzeroSumCount_strict j (by omega)
    rw [show j+2 = j+1+1 by omega]
    simp only [Nat.pow_succ] at h1 hz ⊢
    omega
  · have hh' : r = 1 ∨ r = 3 := by omega
    rcases hh' with rfl | rfl <;> decide +kernel

/-- At or below the candidate second minimum, every nonisolated vertex has degree two or four. -/
theorem original_second_degree_restriction {n : Nat} (v : Fin n) (es : List (Edge (Fin n)))
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) (hs : (neighbors v es).Nodup)
    (h : 243 * graphOnes 0 none false es ≤ 80 * 3^n) :
    (neighbors v es).length = 0 ∨ (neighbors v es).length = 2 ∨ (neighbors v es).length = 4 := by
  let r := (neighbors v es).length
  change r = 0 ∨ r = 2 ∨ r = 4
  by_cases h0 : r = 0
  · exact Or.inl h0
  by_cases h2 : r = 2
  · exact Or.inr (Or.inl h2)
  by_cases h4 : r = 4
  · exact Or.inr (Or.inr h4)
  have hc : constantTerm false es.length = false := by
    cases hb : constantTerm false es.length
    · rfl
    · have hp : 0 < 3^n := Nat.pow_pos (by decide)
      have hh := graphOnes_complemented 0 none false es hb
      omega
  have hp := graphOnes_exact 0 none false es
  rw [hc] at hp
  change 3 * graphOnes 0 none false es = 2 * graphNonzeroCount 0 none es at hp
  have hh := zero_gauge_histogram v 0 es hloop hs
  change 2 * (3^(n-r) * nonzeroSumCount r) ≤ 3 * graphNonzeroCount 0 none es at hh
  have hr : r ≤ n := distinct_length_le n _ hs
  have hg : 0 < 3^(n-r) := Nat.pow_pos (by decide)
  have hf := Nat.mul_lt_mul_of_pos_left (nonzeroSumCount_above_second r (by omega) h2 h4) hg
  rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 20, Nat.mul_assoc, ← Nat.pow_add,
    Nat.sub_add_cancel hr] at hf
  rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 27, Nat.mul_assoc] at hf
  omega

private theorem fourth_histogram : nonzeroSumCount 4 = 60 := by decide +kernel

/-- At the candidate second minimum, a degree-four fiber is pointwise saturated. -/
theorem original_degree_four_saturation {n : Nat} (v : Fin n) (es : List (Edge (Fin n)))
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) (hs : (neighbors v es).Nodup)
    (hd : (neighbors v es).length = 4)
    (h : 243 * graphOnes 0 none false es ≤ 80 * 3^n) :
    243 * graphOnes 0 none false es = 80 * 3^n ∧
      ∀ u : Fin n → C, (graphFiber v 0 none es u).linear = 0 ↔
        (graphFiber v 0 none es u).constant = 0 := by
  have hn : 4 ≤ n := by
    have hh := distinct_length_le n _ hs
    omega
  have hpow : 3^n = 3^(n-4) * 81 := by
    calc
      3^n = 3^((n-4)+4) := congrArg (fun j => (3 : Nat)^j) (by omega)
      _ = 3^(n-4)*81 := by rw [Nat.pow_add]
  have hc : constantTerm false es.length = false := by
    cases hb : constantTerm false es.length
    · rfl
    · have hp : 0 < 3^n := Nat.pow_pos (by decide)
      have hh := graphOnes_complemented 0 none false es hb
      omega
  have hp := graphOnes_exact 0 none false es
  rw [hc] at hp
  change 3 * graphOnes 0 none false es = 2 * graphNonzeroCount 0 none es at hp
  let f (u : Fin n → C) := 2 * (labelTotal (neighbors v es) u 0 != 0).toNat
  let G (u : Fin n → C) := (graphFiber v 0 none es u).nonzeroCount
  have hf : roleMass n f = 2 * (3^(n-4) * 60) := by
    dsimp [f]
    rw [roleMass_mul, mass_neighbor_nonzero v 0 es hs, hd, fourth_histogram]
  have hg : roleMass n G = 3 * graphNonzeroCount 0 none es := mass_graphFiber v 0 none es
  have hle := roleMass_le n f G (fiber_zero_gauge_lower v 0 es hloop)
  have heq : roleMass n f = roleMass n G := by rw [hf, hg] at *; omega
  refine ⟨by omega, ?_⟩
  intro u
  have hx := roleMass_eq_of_le_eq f G (fiber_zero_gauge_lower v 0 es hloop) heq u
  let p := graphFiber v 0 none es u
  have hl : p.linear = labelTotal (neighbors v es) u 0 := vertexCoeffs_linear v _ _ es hloop
  change 2 * (labelTotal (neighbors v es) u 0 != 0).toNat = p.nonzeroCount at hx
  have ha : p.quadratic = 0 := (graphFiber_even v 0 none es hloop (by simp [hd]) u).1
  have hq : p.nonzeroCount = fiberCount p.quadratic p.linear p.constant := fiberCount_eq ..
  rw [← hl, hq, ha] at hx
  have hcheck : ∀ b c : K, 2 * (b != 0).toNat = fiberCount 0 b c → (b = 0 ↔ c = 0) := by
    decide +kernel
  exact hcheck _ _ hx

end ViramelisI.Quadratic
