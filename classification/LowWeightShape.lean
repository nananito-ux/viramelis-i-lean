module
public import QuadraticRepresentations

@[expose] public section
namespace ViramelisI.Quadratic

theorem supportSize_zero_coeffs {n : Nat} (a : Fin n → K) (h : supportSize a = 0) :
    ∀ i, a i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [supportSize] at h
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · by_cases hh : a 0 = 0
      · exact hh
      · rw [bne_iff_ne.mpr hh] at h
        simp [Bool.toNat] at h
    · exact ih (fun i => a i.succ) (by omega) j

theorem supportSize_one_coeffs {n : Nat} (a : Fin n → K) (h : supportSize a = 1) :
    ∃ (i : Fin n) (c : K), c ≠ 0 ∧ a = delta i c := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    simp only [supportSize] at h
    by_cases h0 : a 0 = 0
    · have htail : supportSize (fun i => a i.succ) = 1 := by simpa [h0, Bool.toNat] using h
      obtain ⟨i,c,hc,he⟩ := ih (fun i => a i.succ) htail
      refine ⟨i.succ,c,hc,?_⟩
      funext j
      refine Fin.cases ?_ (fun w => ?_) j
      · simp [delta, h0, Ne.symm (Fin.succ_ne_zero i)]
      · exact (congrFun he w).trans (by simp [delta])
    · have hb := bne_iff_ne.mpr h0
      have htail : supportSize (fun i => a i.succ) = 0 := by
        rw [hb] at h
        change supportSize (fun i => a i.succ) + 1 = 1 at h
        omega
      refine ⟨0, a 0, h0, ?_⟩
      funext j
      refine Fin.cases ?_ (fun w => ?_) j
      · simp [delta]
      · simp [delta, Fin.succ_ne_zero, supportSize_zero_coeffs _ htail]

def specialTwoTerm (a b x y : K) : K :=
  (QuadCoeffs.mk (mul (inv a) (square (mul b y))) (mul b y) a).at x

theorem HQuad.mass_one_third_shape {n : Nat} (p : HQuad n) (h : 3*p.mass = 3^n) :
    ∃ i j : Fin n, i ≠ j ∧ ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧
      ∀ x : Fin n → K, p.eval x = specialTwoTerm a b (x i) (x j) := by
  induction p with
  | base => contradiction
  | @step n a A B ih =>
    have hn : 0 < 3^n := Nat.pow_pos (by decide)
    by_cases ha : a = 0
    · subst a
      by_cases hA : supportSize A = 0
      · rw [HQuad.mass_lift A B hA, Nat.pow_succ] at h
        obtain ⟨i,j,hij,a,b,ha,hb,hx⟩ := ih (by omega)
        refine ⟨i.succ,j.succ,(fun he => hij (Fin.succ_inj.mp he)),a,b,ha,hb,?_⟩
        intro x
        simp only [HQuad.eval, linearValue_support_zero _ hA]
        have h00 : ∀ c x : K, (QuadCoeffs.mk c 0 0).at x = c := by decide +kernel
        rw [h00, hx]
      · have hb := HQuad.mass_lin_branch A B (by omega)
        rw [Nat.pow_succ] at h hb
        omega
    · obtain hs | hs := HQuad.square_branch_gap a A B ha
      · obtain ⟨j,b,hb,hA⟩ := supportSize_one_coeffs A hs.2.1
        refine ⟨0,j.succ,Ne.symm (Fin.succ_ne_zero j),a,b,ha,hb,?_⟩
        intro x
        let u (i : Fin n) := x i.succ
        have hB := HQuad.eval_all_of_mass_zero _ hs.2.2 u
        rw [HQuad.eval_residual] at hB
        have add_cancel (c d : K) (hcd : ViramelisI.Quadratic.add c d = 0) : c = d := by
          revert c d; decide +kernel
        have hc := add_cancel _ _ hB
        change (QuadCoeffs.mk (B.eval u) (linearValue A u) a).at (x 0) = _
        rw [hc, hA, linearValue_delta]
        rfl
      · have hh := hs.1
        rw [Nat.pow_succ] at h hh
        omega

theorem specialTwoTerm_probe (a b x0 y0 x1 y1 : K)
    (hx : x0 = 0 ∨ x1 = 0) (hy : y0 = 0 ∨ y1 = 0)
    (hxy : x0 = 0 ∨ y1 = 0) (hyx : x1 = 0 ∨ y0 = 0) :
    add (specialTwoTerm a b (add x0 x1) (add y0 y1))
      (add (specialTwoTerm a b x0 y0) (specialTwoTerm a b x1 y1)) = 0 := by
  -- For disjoint probes missing at least one of the two indices, mixed weight vanishes.
  have mul_zero (a : K) : mul a 0 = 0 := by revert a; decide +kernel
  have zero_mul (a : K) : mul 0 a = 0 := by revert a; decide +kernel
  by_cases hx00 : x0 = 0
  · subst x0
    rcases hyx with h | h
    · subst x1
      rcases hy with h | h
      · subst y0
        simp [specialTwoTerm, QuadCoeffs.at, zero_add, add_zero, add_self, mul_zero, square]
      · subst y1
        simp [specialTwoTerm, QuadCoeffs.at, add_zero, add_self, mul_zero, square]
    · subst y0
      simp [specialTwoTerm, QuadCoeffs.at, zero_add, add_self, mul_zero, square]
  · have h1 := hx.resolve_left hx00
    have h2 := hxy.resolve_left hx00
    subst x1 y1
    simp [specialTwoTerm, QuadCoeffs.at, add_zero, add_self, mul_zero, square]

/-- At weight 1/3, a loopless simple graph has no mixed edge outside the one
    pair exhibited by the low-weight normal form. -/
theorem graph_low_single_pair {n : Nat} (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (h : 3 * graphNonzeroCount k g es = 3^n) :
    ∃ i j : Fin n, i ≠ j ∧ ∀ v w : Fin n, v ≠ w →
      ¬((v = i ∧ w = j) ∨ (v = j ∧ w = i)) → edgeCount v w es = 0 := by
  rw [graphNonzeroCount_as_mass] at h
  obtain ⟨i,j,hij,a,b,ha,hb,he⟩ := HQuad.mass_one_third_shape _ h
  refine ⟨i,j,hij,?_⟩
  intro v w hvw hpair
  have hx : onPair v w = fun u => add (onOne v u) (onOne w u) := by
    funext u
    by_cases hu : u = v
    · simp [onPair, onOne, hu, hvw, add_zero]
    · by_cases hw : u = w
      · simp [onPair, onOne, hw, Ne.symm hvw, zero_add]
      · simp [onPair, onOne, hu, hw, zero_add]
  have hdis (u : Fin n) : onOne v u = 0 ∨ onOne w u = 0 := by
    by_cases h : u = v
    · exact Or.inr (by simp [onOne, h, hvw])
    · exact Or.inl (by simp [onOne, h])
  have hh1 : onOne v i = 0 ∨ onOne w j = 0 := by
    by_cases hi : i = v
    · have hj : j ≠ w := fun hj => hpair (Or.inl ⟨hi.symm,hj.symm⟩)
      exact Or.inr (by simp [onOne, hj])
    · exact Or.inl (by simp [onOne, hi])
  have hh2 : onOne w i = 0 ∨ onOne v j = 0 := by
    by_cases hi : i = w
    · have hj : j ≠ v := fun hj => hpair (Or.inr ⟨hj.symm,hi.symm⟩)
      exact Or.inr (by simp [onOne, hj])
    · exact Or.inl (by simp [onOne, hi])
  have hzero := specialTwoTerm_probe a b (onOne v i) (onOne v j) (onOne w i) (onOne w j)
    (hdis i) (hdis j) hh1 hh2
  have hm := mixed_coefficient (square (t k g)) v w hvw es
  rw [← HQuad.eval_graph, ← HQuad.eval_graph, ← HQuad.eval_graph, he, he, he, hx] at hm
  rw [hzero] at hm
  change (0 : K) = parityScalar 1 (edgeCount v w es) at hm
  have hh := hs.2 v w hvw
  unfold parityScalar at hm
  split at hm
  · contradiction
  · omega

end ViramelisI.Quadratic
