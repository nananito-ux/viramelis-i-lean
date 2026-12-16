module
public import EvenVertexBound
public import CoordinateAveraging

@[expose] public section
namespace ViramelisI.Quadratic

theorem roleMass_eq_of_le_eq {n : Nat} (f g : (Fin n → C) → Nat)
    (hle : ∀ u, f u ≤ g u) (heq : roleMass n f = roleMass n g) : ∀ u, f u = g u := by
  induction n with
  | zero =>
    intro u
    have hu : u = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
    rw [hu]
    exact heq
  | succ n ih =>
    let F (c : C) (u : Fin n → C) := f (Fin.cases c u)
    let G (c : C) (u : Fin n → C) := g (Fin.cases c u)
    change roleMass n (F 0) + roleMass n (F 1) + roleMass n (F 2) =
      roleMass n (G 0) + roleMass n (G 1) + roleMass n (G 2) at heq
    have hl (c : C) : roleMass n (F c) ≤ roleMass n (G c) := roleMass_le n _ _ (fun u => hle _)
    have h0 := hl 0
    have h1 := hl 1
    have h2 := hl 2
    have hx (c : C) : roleMass n (F c) = roleMass n (G c) := by
      have hc : ∀ j : C, j = 0 ∨ j = 1 ∨ j = 2 := by decide +kernel
      rcases hc c with rfl | rfl | rfl <;> omega
    intro u
    have hu : Fin.cases (u 0) (fun j => u j.succ) = u := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp
    rw [← hu]
    exact ih (F _) (G _) (fun _ => hle _) (hx _) _

def graphFiber {n : Nat} (v : Fin n) (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (u : Fin n → C) : QuadCoeffs :=
  vertexCoeffs v (square (t k g)) (fun w => z k (u w)) es

def graphLabelScore {n : Nat} (k : C) (g : Option C) (es : List (Edge (Fin n)))
    (u : Fin n → C) : Nat := (graphForm k g u es != 0).toNat

theorem graphFiber_score {n : Nat} (v : Fin n) (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (u : Fin n → C) :
    (graphFiber v k g es u).nonzeroCount =
      graphLabelScore k g es (roleSet v 0 u) + graphLabelScore k g es (roleSet v 1 u) +
        graphLabelScore k g es (roleSet v 2 u) := by
  have he (c : C) :
      (fun w => z k (roleSet v c u w)) =
        vertexUpdate v (z k c) (fun w => z k (u w)) := by
    funext w
    by_cases hw : w = v <;> simp [roleSet, vertexUpdate, hw]
  simp only [graphLabelScore, graphForm_eq_weighted, he]
  rw [weighted_fiber_permutation k (fun x =>
    weightedGraph (square (t k g)) (vertexUpdate v x (fun w => z k (u w))) es != 0)]
  change nonzeroLabels.countP _ = _
  congr 1
  funext x
  rw [graphFiber, vertexCoeffs_at]

private theorem fiber_even_le (b c : K) :
    2 * (b != 0).toNat ≤ fiberCount 0 b c := by revert b c; decide +kernel

theorem graphFiber_even {n : Nat} (v : Fin n) (k : C) (g : Option C) (es : List (Edge (Fin n)))
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) (he : (neighbors v es).length % 2 = 0)
    (u : Fin n → C) :
    let p := graphFiber v k g es u
    p.quadratic = 0 ∧ p.linear = labelTotal (neighbors v es) u k := by
  have hh := vertexCoeffs_quadratic v (square (t k g)) (fun w => z k (u w)) es hloop
  rw [← neighbors_length v es, he] at hh
  exact ⟨by simpa [graphFiber] using hh,
      vertexCoeffs_linear v _ _ es hloop⟩

theorem graphFiber_even_lower {n : Nat} (v : Fin n) (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (he : (neighbors v es).length % 2 = 0) (u : Fin n → C) :
    2 * (labelTotal (neighbors v es) u k != 0).toNat ≤ (graphFiber v k g es u).nonzeroCount := by
  let p := graphFiber v k g es u
  have ⟨hq, hl⟩ := graphFiber_even v k g es hloop he u
  have hf : p.nonzeroCount = fiberCount p.quadratic p.linear p.constant := fiberCount_eq ..
  rw [hq, hl] at hf
  rw [hf]
  exact fiber_even_le _ _

theorem mass_graphFiber {n : Nat} (v : Fin n) (k : C) (g : Option C) (es : List (Edge (Fin n))) :
    roleMass n (fun u => (graphFiber v k g es u).nonzeroCount) = 3 * graphNonzeroCount k g es := by
  simp only [graphFiber_score]
  exact roleMass_coordinate v (graphLabelScore k g es)

theorem mass_neighbor_nonzero {n : Nat} (v : Fin n) (k : C) (es : List (Edge (Fin n)))
    (hs : (neighbors v es).Nodup) :
    let r := (neighbors v es).length
    roleMass n (fun u => (labelTotal (neighbors v es) u k != 0).toNat) =
      3^(n-r) * nonzeroSumCount r := by
  simpa only [toNat_sum_count, nonzeroSumCount] using
    roleMass_labelTotal n (neighbors v es) hs k (fun x => (x != 0).toNat)

theorem graphNonzeroCount_even_any {n : Nat} (v : Fin n) (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hs : (neighbors v es).Nodup) (he : (neighbors v es).length % 2 = 0)
    (hd : 2 ≤ (neighbors v es).length) :
    4 * 3^n ≤ 9 * graphNonzeroCount k g es := by
  let r := (neighbors v es).length
  have hr : r ≤ n := distinct_length_le n _ hs
  have hm := roleMass_le n _ _ (graphFiber_even_lower v k g es hloop he)
  rw [mass_graphFiber, roleMass_mul, mass_neighbor_nonzero v k es hs] at hm
  change 2 * (3^(n-r) * nonzeroSumCount r) ≤ 3 * graphNonzeroCount k g es at hm
  have hb := Nat.mul_le_mul_left (3^(n-r)) (nonzeroSumCount_ge r hd)
  rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 2, Nat.mul_assoc, ← Nat.pow_add,
    Nat.sub_add_cancel hr] at hb
  rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 3, Nat.mul_assoc] at hb
  omega

theorem graphNonzeroCount_even_any_strict {n : Nat} (v : Fin n) (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hs : (neighbors v es).Nodup) (he : (neighbors v es).length % 2 = 0)
    (hd : 3 ≤ (neighbors v es).length) :
    4 * 3^n < 9 * graphNonzeroCount k g es := by
  let r := (neighbors v es).length
  have hr : r ≤ n := distinct_length_le n _ hs
  have hm := roleMass_le n _ _ (graphFiber_even_lower v k g es hloop he)
  rw [mass_graphFiber, roleMass_mul, mass_neighbor_nonzero v k es hs] at hm
  change 2 * (3^(n-r) * nonzeroSumCount r) ≤ 3 * graphNonzeroCount k g es at hm
  have hp : 0 < 3^(n-r) := Nat.pow_pos (by decide)
  have hb := Nat.mul_lt_mul_of_pos_left (nonzeroSumCount_strict r hd) hp
  rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 2, Nat.mul_assoc, ← Nat.pow_add,
    Nat.sub_add_cancel hr] at hb
  rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 3, Nat.mul_assoc] at hb
  omega

theorem graphOnes_even_any {n : Nat} (v : Fin n) (k : C) (g : Option C) (eps : Bool)
    (es : List (Edge (Fin n))) (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hs : (neighbors v es).Nodup) (he : (neighbors v es).length % 2 = 0)
    (hd : 2 ≤ (neighbors v es).length) :
    8 * 3^n ≤ 27 * graphOnes k g eps es := by
  cases hb : constantTerm eps es.length
  · have hf := graphNonzeroCount_even_any v k g es hloop hs he hd
    have ht := graphOnes_exact k g eps es
    rw [hb] at ht
    change 3 * graphOnes k g eps es = 2 * graphNonzeroCount k g es at ht
    omega
  · have ht := graphOnes_complemented k g eps es hb
    omega

private theorem fiber_even_saturation (b c : K)
    (h : 2 * (b != 0).toNat = fiberCount 0 b c) :
    c = 0 ↔ b = 0 := by revert b c; decide +kernel

/-- At the even-vertex minimum the degree is two and every single fiber attains the bound. -/
theorem graphNonzeroCount_even_equality {n : Nat} (v : Fin n) (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hs : (neighbors v es).Nodup) (he : (neighbors v es).length % 2 = 0)
    (hd : 2 ≤ (neighbors v es).length)
    (hm : 4 * 3^n = 9 * graphNonzeroCount k g es) :
    (neighbors v es).length = 2 ∧
      ∀ u : Fin n → C, (graphFiber v k g es u).constant = 0 ↔ (graphFiber v k g es u).linear = 0 := by
  have hd2 : (neighbors v es).length = 2 := by
    by_cases h : (neighbors v es).length = 2
    · exact h
    · have hgt := graphNonzeroCount_even_any_strict v k g es hloop hs he (by omega)
      omega
  refine ⟨hd2, ?_⟩
  let f (u : Fin n → C) := 2 * (labelTotal (neighbors v es) u k != 0).toNat
  let G (u : Fin n → C) := (graphFiber v k g es u).nonzeroCount
  have hmassf : roleMass n f = 2 * (3^(n-2) * 6) := by
    dsimp [f]
    rw [roleMass_mul, mass_neighbor_nonzero v k es hs, hd2]
    rfl
  have hmassG : roleMass n G = 3 * graphNonzeroCount k g es := mass_graphFiber v k g es
  have hpow : 3^n = 3^(n-2) * 9 := by
    have hnn : 2 ≤ n := by
      have h := distinct_length_le n _ hs
      omega
    have hex : n = (n-2)+2 := by omega
    calc
      3^n = 3^((n-2)+2) := congrArg (fun j => (3 : Nat)^j) hex
      _ = 3^(n-2)*9 := by rw [Nat.pow_add]
  have hmass : roleMass n f = roleMass n G := by
    rw [hmassf, hmassG]
    rw [hpow] at hm
    omega
  intro u
  have hx := roleMass_eq_of_le_eq f G (graphFiber_even_lower v k g es hloop he) hmass u
  let p := graphFiber v k g es u
  have ⟨hq, hl⟩ := graphFiber_even v k g es hloop he u
  change 2 * (labelTotal (neighbors v es) u k != 0).toNat = p.nonzeroCount at hx
  have hf : p.nonzeroCount = fiberCount p.quadratic p.linear p.constant := fiberCount_eq ..
  rw [hf, hq, ← hl] at hx
  exact fiber_even_saturation _ _ hx

end ViramelisI.Quadratic
