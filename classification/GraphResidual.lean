module
public import AllGraphBound

@[expose] public section
namespace ViramelisI.Quadratic

def HQuad.linearEdge {n : Nat} (d : K) (a b : Fin n → K) : HQuad n :=
  (HQuad.prodLinear a b).addSquares
    (fun i => ViramelisI.Quadratic.add (mul d (square (a i))) (mul d (square (b i))))

private theorem squareSum_add_fields {n : Nat} (a b x : Fin n → K) :
    squareSum (fun i => add (a i) (b i)) x = add (squareSum a x) (squareSum b x) := by
  induction n with
  | zero => exact (zero_add 0).symm
  | succ n ih => simp only [squareSum, ih, add_mul, field_add_interchange]

theorem HQuad.eval_linearEdge {n : Nat} (d : K) (a b x : Fin n → K) :
    (HQuad.linearEdge d a b).eval x = edgeWeight d (linearValue a x) (linearValue b x) := by
  simp only [HQuad.linearEdge, HQuad.eval_addSquares, HQuad.eval_prodLinear,
    squareSum_add_fields, squareSum_from_linear, edgeWeight]

def HQuad.linearGraph {m n : Nat} (d : K) (f : Fin m → (Fin n → K))
    (es : List (Edge (Fin m))) : HQuad n :=
  es.foldr (fun e acc => acc.add (HQuad.linearEdge d (f e.1) (f e.2))) (.zero n)

theorem HQuad.eval_linearGraph {m n : Nat} (d : K) (f : Fin m → (Fin n → K))
    (es : List (Edge (Fin m))) (x : Fin n → K) :
    (HQuad.linearGraph d f es).eval x = weightedGraph d (fun v => linearValue (f v) x) es := by
  induction es with
  | nil => exact HQuad.eval_zero _
  | cons e rest ih =>
    change ((HQuad.linearGraph d f rest).add (HQuad.linearEdge d _ _)).eval x =
      ViramelisI.Quadratic.add (weightedGraph d (fun v => linearValue (f v) x) rest)
        (edgeWeight d (linearValue (f e.1) x) (linearValue (f e.2) x))
    rw [HQuad.eval_add, HQuad.eval_linearEdge, ih]

def neighborLinear {n : Nat} (l : List (Fin n)) (x : Fin n → K) : K :=
  l.foldr (fun i acc => add acc (x i)) 0

def neighborCoeffs {n : Nat} (l : List (Fin n)) : Fin n → K :=
  l.foldr (fun v a i => add (a i) (delta v 1 i)) (fun _ => 0)

theorem linearValue_neighborCoeffs {n : Nat} (l : List (Fin n)) (x : Fin n → K) :
    linearValue (neighborCoeffs l) x = neighborLinear l x := by
  induction l with
  | nil => exact linearValue_support_zero _ (supportSize_zero n) x
  | cons v rest ih =>
    have hm (x : K) : mul 1 x = x := by revert x; decide +kernel
    change linearValue (fun i => add (neighborCoeffs rest i) (delta v 1 i)) x =
      add (neighborLinear rest x) (x v)
    rw [linearValue_add, ih, linearValue_delta, hm]

def maskedBasis {n : Nat} (v i : Fin n) : Fin n → K :=
  if i = v then fun _ => 0 else delta i 1

theorem linearValue_maskedBasis {n : Nat} (v i : Fin n) (u : Fin n → K) :
    linearValue (maskedBasis v i) u = vertexUpdate v 0 u i := by
  by_cases h : i = v
  · simp [maskedBasis, vertexUpdate, h, linearValue_support_zero _ (supportSize_zero n)]
  · have hm (x : K) : mul 1 x = x := by revert x; decide +kernel
    simp [maskedBasis, vertexUpdate, h, linearValue_delta, hm]

def graphResidual {n : Nat} (v : Fin n) (d a : K) (es : List (Edge (Fin n))) : HQuad n :=
  (HQuad.linearGraph d (maskedBasis v) es).addSquares
    (fun w => mul (inv a) (square (neighborCoeffs (neighbors v es) w)))

theorem graphResidual_eval {n : Nat} (v : Fin n) (d a : K)
    (es : List (Edge (Fin n))) (x : Fin n → K) :
    (graphResidual v d a es).eval x =
      add (weightedGraph d (vertexUpdate v 0 x) es)
          (mul (inv a) (square (neighborLinear (neighbors v es) x))) := by
  simp only [graphResidual, HQuad.eval_addSquares, HQuad.eval_linearGraph, linearValue_maskedBasis,
    squareSum_from_linear, linearValue_neighborCoeffs]

theorem quad_at_zero (p : QuadCoeffs) : p.at 0 = p.constant := by
  cases p with
  | mk a b c =>
    have hh : ∀ a b c : K, (QuadCoeffs.mk a b c).at 0 = a := by decide +kernel
    exact hh _ _ _

theorem graphResidual_fiber {n : Nat} (v : Fin n) (d a : K)
    (es : List (Edge (Fin n))) (hloop : ∀ e ∈ es, e.1 ≠ e.2) (u : Fin n → K) :
    let p := vertexCoeffs v d u es
    (graphResidual v d a es).eval u = add p.constant (mul (inv a) (square p.linear)) := by
  dsimp only
  rw [graphResidual_eval, ← vertexCoeffs_at, quad_at_zero, vertexCoeffs_linear v d u es hloop]
  rfl

theorem mass_grounded {n : Nat} (p : HQuad n) (k : C) :
    roleMass n (fun u => (p.eval (fun v => z k (u v)) != 0).toNat) = p.mass := by
  let f (u : Fin n → C) := (p.eval (fun v => omegaPow (u v)) != 0).toNat
  have hh (u : Fin n → C) :
      (p.eval (fun v => z k (u v)) != 0).toNat = f (roleShift (0-(k+k)) u) := by
    have hz : ∀ k x : C, z k x = omegaPow (x+(0-(k+k))) := by decide +kernel
    simp [f, roleShift, hz]
  rw [roleMass_congr n hh, roleMass_shift]
  rfl

private theorem residual_lower_local (a b c : K) (h : a ≠ 0) :
    1 + (add c (mul (inv a) (square b)) != 0).toNat ≤ fiberCount a b c := by
  revert a b c; decide +kernel

private theorem residual_zero_local (a b c : K) (h : a ≠ 0)
    (hz : add c (mul (inv a) (square b)) = 0) :
    fiberCount a b c + 2 * (b != 0).toNat = 3 := by
  revert a b c; decide +kernel

theorem graphResidual_mass_lower {n : Nat} (v : Fin n) (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hodd : (neighbors v es).length % 2 = 1) (hd : square (t k g) ≠ 0) :
    let d := square (t k g)
    3^n + (graphResidual v d d es).mass ≤ 3 * graphNonzeroCount k g es := by
  let d := square (t k g)
  let D := graphResidual v d d es
  have hh (u : Fin n → C) :
      1 + (D.eval (fun i => z k (u i)) != 0).toNat ≤ (graphFiber v k g es u).nonzeroCount := by
    let p := graphFiber v k g es u
    have hq : p.quadratic = d := by
      have hh := vertexCoeffs_quadratic v d (fun w => z k (u w)) es hloop
      rw [← neighbors_length v es, hodd] at hh
      simpa [p, graphFiber, d] using hh
    have hD : D.eval (fun i => z k (u i)) = add p.constant (mul (inv d) (square p.linear)) :=
      graphResidual_fiber v d d es hloop _
    have hf : p.nonzeroCount = fiberCount p.quadratic p.linear p.constant := fiberCount_eq ..
    rw [hq] at hf
    rw [hD, hf]
    exact residual_lower_local _ _ _ hd
  have hp := roleMass_le n _ _ hh
  rw [roleMass_add, roleMass_one, mass_grounded D k, mass_graphFiber] at hp
  exact hp

theorem graphResidual_zero_formula {n : Nat} (v : Fin n) (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hs : (neighbors v es).Nodup) (hodd : (neighbors v es).length % 2 = 1)
    (hd : square (t k g) ≠ 0)
    (hz : (graphResidual v (square (t k g)) (square (t k g)) es).mass = 0) :
    let r := (neighbors v es).length
    3 * graphNonzeroCount k g es + 2 * (3^(n-r) * nonzeroSumCount r) = 3 * 3^n := by
  let d := square (t k g)
  let D := graphResidual v d d es
  have hh (u : Fin n → C) :
      (graphFiber v k g es u).nonzeroCount + 2 * (labelTotal (neighbors v es) u k != 0).toNat = 3 := by
    let p := graphFiber v k g es u
    have hq : p.quadratic = d := by
      have hh := vertexCoeffs_quadratic v d (fun w => z k (u w)) es hloop
      rw [← neighbors_length v es, hodd] at hh
      simpa [p, graphFiber, d] using hh
    have hl : p.linear = labelTotal (neighbors v es) u k := vertexCoeffs_linear v _ _ es hloop
    have hD := graphResidual_fiber v d d es hloop (fun i => z k (u i))
    have h0 := HQuad.eval_all_of_mass_zero D hz (fun i => z k (u i))
    change D.eval _ = add p.constant (mul (inv d) (square p.linear)) at hD
    rw [hD] at h0
    have hf : p.nonzeroCount = fiberCount p.quadratic p.linear p.constant := fiberCount_eq ..
    rw [hq] at hf
    rw [hf, ← hl]
    exact residual_zero_local _ _ _ hd h0
  have hp := roleMass_congr n hh
  rw [roleMass_add, mass_graphFiber, roleMass_mul, mass_neighbor_nonzero v k es hs] at hp
  have hc := roleMass_mul n 3 (fun _ => 1)
  simp only [Nat.mul_one, roleMass_one] at hc
  rwa [hc] at hp

private theorem neighborSum_upper (n r : Nat) (hr : r ≤ n) (h : 2 ≤ r) :
    9 * (3^(n-r) * nonzeroSumCount r) ≤ 7 * 3^n := by
  have hh : 9 * nonzeroSumCount r ≤ 7 * 3^r := by
    by_cases h2 : r = 2
    · rw [h2]; decide +kernel
    · obtain ⟨j,hj⟩ : ∃ j, r = j+1 := ⟨r-1, by omega⟩
      have ht := nonzeroSumCount_ge j (by omega)
      have hh := nonzeroSumCount_succ j
      rw [hj, Nat.pow_succ]
      rw [Nat.pow_succ] at hh
      omega
  have hm := Nat.mul_le_mul_left (3^(n-r)) hh
  rw [← Nat.mul_assoc (3^(n-r)) 7 _, Nat.mul_comm (3^(n-r)) 7, Nat.mul_assoc,
    ← Nat.pow_add, Nat.sub_add_cancel hr] at hm
  rw [← Nat.mul_assoc, Nat.mul_comm (3^(n-r)) 9, Nat.mul_assoc] at hm
  exact hm

/-- At the target weight 4/9, every odd vertex with a nonzero square term
    has a residual of exact weight 1/3, expressed on the full sample space. -/
theorem graphResidual_one_third_of_equality {n : Nat} (v : Fin n) (k : C) (g : Option C)
    (es : List (Edge (Fin n))) (hs : SimpleEdges es)
    (hodd : (neighbors v es).length % 2 = 1) (hd : square (t k g) ≠ 0)
    (he : 9 * graphNonzeroCount k g es = 4 * 3^n) :
    let d := square (t k g)
    3 * (graphResidual v d d es).mass = 3^n := by
  let d := square (t k g)
  let D := graphResidual v d d es
  have hl := graphResidual_mass_lower v k g es hs.1 hodd hd
  change 3^n + D.mass ≤ 3 * graphNonzeroCount k g es at hl
  have hns := simple_neighbor_nodup es hs v
  let r := (neighbors v es).length
  have hr : r ≤ n := distinct_length_le n _ hns
  have hm : 0 < D.mass := by
    by_cases hz : D.mass = 0
    · have hp := graphResidual_zero_formula v k g es hs.1 hns hodd hd hz
      change 3 * graphNonzeroCount k g es + 2 * (3^(n-r) * nonzeroSumCount r) = 3 * 3^n at hp
      have hn : 0 < 3^n := Nat.pow_pos (by decide)
      by_cases h1 : r = 1
      · have hb : 1 ≤ n := by omega
        have hpow : 3^(n-1) * 3 = 3^n := by
          rw [← Nat.pow_succ]
          exact congrArg (fun r => (3 : Nat)^r) (Nat.sub_add_cancel hb)
        rw [h1, show nonzeroSumCount 1 = 3 by decide +kernel, hpow] at hp
        omega
      · have hr' : r % 2 = 1 := hodd
        have hh := neighborSum_upper n r hr (by omega)
        omega
    · omega
  have hlow := HQuad.mass_positive_lower D hm
  change 3 * D.mass = _
  omega

end ViramelisI.Quadratic
