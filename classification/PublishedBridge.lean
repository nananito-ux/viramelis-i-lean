module
public import LogCorollaries
public import PublishedSolution

@[expose] public section
namespace ViramelisI.Quadratic

open Lean.Grind
attribute [local instance] Semiring.natCast
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem total_roleMass (n : Nat) (f : (Fin n → C) → Nat) : Eight.total n f = roleMass n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Eight.total, Eight.sum3, roleMass, ih]
    rfl

def decodeTable (m : Fin 64) : Cycle.Table :=
  ⟨m.val.testBit 0,m.val.testBit 1,m.val.testBit 2,m.val.testBit 3,m.val.testBit 4,m.val.testBit 5⟩

theorem decodeTable_cell (m : Fin 64) (a b : C) :
    Saddle.cell (decodeTable m) a b = maskTable m.val a b := by
  revert m a b
  decide +kernel

section Probability
variable {R : Type} [CommRing R]

def weightedOnes {n : Nat} (F : C → C → Bool) (es : List (Edge (Fin n))) (a b c : R) : R :=
  Saddle.sample a b c n (fun u => if tableSignal F u es then 1 else 0)

theorem sample_uniform_count (n : Nat) (q : R) (f : (Fin n → C) → Nat) :
    Saddle.sample q q q n (fun u => (NatCast.natCast (f u) : R)) =
      q^n * (NatCast.natCast (roleMass n f) : R) := by
  induction n with
  | zero => simp [Saddle.sample, roleMass, Semiring.pow_zero, Semiring.one_mul]
  | succ n ih =>
    simp only [Saddle.sample, ih]
    change (Saddle.pick q q q (fun x => q^n * (NatCast.natCast (roleMass n (fun u => f (Fin.cases x u))) : R))) = _
    rw [Saddle.pickUniform q (q^n) (fun x => roleMass n fun u => f (Fin.cases x u))]
    change q * q^n * (NatCast.natCast (roleMass (n+1) f) : R) = _
    rw [Semiring.pow_succ]
    grind

theorem weightedOnes_uniform {n : Nat} (F : C → C → Bool) (es : List (Edge (Fin n))) (q : R) :
    weightedOnes F es q q q = q^n * (NatCast.natCast (tableOnes F es) : R) := by
  unfold weightedOnes tableOnes
  have hh (u : Fin n → C) :
      (if tableSignal F u es then (1:R) else 0) = (NatCast.natCast (tableSignal F u es).toNat : R) := by
    cases tableSignal F u es <;> simp [Bool.toNat, Semiring.natCast_zero, Semiring.natCast_one]
  simp only [hh, sample_uniform_count]

theorem weighted_sample_castLE {m n : Nat} (h : m ≤ n) (a b c : R) (hs : a+b+c=1)
    (f : (Fin m → C) → R) :
    Saddle.sample a b c n (fun u => f (u ∘ Fin.castLE h)) = Saddle.sample a b c m f := by
  induction m generalizing n with
  | zero =>
    have h0 (u : Fin n → C) : u ∘ Fin.castLE h = fun i => Fin.elim0 i := by
      funext i; exact Fin.elim0 i
    simp only [h0,Saddle.sample]
    exact Saddle.constant a b c hs n _
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h' : m ≤ n := by omega
      have hh (u : Fin n → C) (c : C) :
          (Eight.push c u) ∘ Fin.castLE h = Eight.push c (u ∘ Fin.castLE h') := by
        funext i
        refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
      simp only [Saddle.sample, hh]
      congr
      funext x
      exact ih h' (fun u => f (Fin.cases x u))

theorem weightedOnes_castLE {m n : Nat} (h : m ≤ n) (a b c : R) (hs : a+b+c=1)
    (F : C → C → Bool) (es : List (Edge (Fin m))) :
    weightedOnes F (mapEdges (Fin.castLE h) es) a b c = weightedOnes F es a b c := by
  simp only [weightedOnes, tableSignal_map]
  exact weighted_sample_castLE h a b c hs (fun u => if tableSignal F u es then 1 else 0)

theorem c4_signal_cell (F : Cycle.Table) (u : Fin 4 → C) :
    tableSignal (Saddle.cell F) u c4Edges =
      (Saddle.cell F (u 0) (u 2) ^^ Saddle.cell F (u 0) (u 3) ^^
       Saddle.cell F (u 1) (u 2) ^^ Saddle.cell F (u 1) (u 3)) := by
  have hh : ∀ a b c d : Bool, ((((false ^^ d) ^^ c) ^^ b) ^^ a) = (a ^^ b ^^ c ^^ d) := by decide +kernel
  exact hh _ _ _ _

theorem weighted_c4_raw (F : Cycle.Table) (a b c : R) :
    weightedOnes (Saddle.cell F) c4Edges a b c = Cycle.raw a b c F := by
  simp only [weightedOnes, Saddle.sample, Eight.push, c4_signal_cell, Fin.cases_zero,
    show ∀ (x : C) (u : Fin 3 → C), Fin.cases x u 1 = u 0 by intros; rfl,
    show ∀ (x : C) (u : Fin 3 → C), Fin.cases x u 2 = u 1 by intros; rfl,
    show ∀ (x : C) (u : Fin 3 → C), Fin.cases x u 3 = u 2 by intros; rfl,
    show ∀ (x : C) (u : Fin 2 → C), Fin.cases x u 1 = u 0 by intros; rfl,
    show ∀ (x : C) (u : Fin 2 → C), Fin.cases x u 2 = u 1 by intros; rfl,
    show ∀ (x : C) (u : Fin 1 → C), Fin.cases x u 1 = u 0 by intros; rfl]
  rfl

theorem weighted_c4_compat (F : Cycle.Table) (a b c : R) (hs : a+b+c=1) :
    weightedOnes (Saddle.cell F) c4Edges a b c = Saddle.prob (Saddle.four 0) F a b c := by
  rw [weighted_c4_raw, Saddle.square 0 F a b c hs]

def WeightedTableWin [LE R] (m : Fin 64) (n : Nat) (a b c : R) : Prop :=
  ∀ es : List (Edge (Fin n)), SimpleEdges es → es ≠ [] → 8 ≤ 27 * weightedOnes (maskTable m.val) es a b c

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem weighted_graph_rigidity {n : Nat} (hn : 4 ≤ n) (m : Fin 64) (a b c : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1)
    (h : WeightedTableWin m n a b c) :
    3*a=1 ∧ a=b ∧ b=c := by
  let es := mapEdges (Fin.castLE hn) c4Edges
  have hs' : SimpleEdges es := simple_map (castLE_inj hn) _ c4_base_simple
  have hn' : es ≠ [] := by
    intro h
    have hh := congrArg List.length h
    change 4 = 0 at hh
    contradiction
  have hWin := h es hs' hn'
  change 8 ≤ 27 * weightedOnes (maskTable m.val) (mapEdges (Fin.castLE hn) c4Edges) a b c at hWin
  have htab : maskTable m.val = Saddle.cell (decodeTable m) := (funext fun a => funext (decodeTable_cell m a)).symm
  rw [weightedOnes_castLE hn a b c hs, htab, weighted_c4_compat _ _ _ _ hs] at hWin
  exact Saddle.rigidity 0 _ a b c ha hb hc hs hWin

theorem power_uniform (q : R) (hq : 3*q=1) (n : Nat) :
    0 ≤ q^n ∧ q^n * (3:R)^n = 1 := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Semiring.pow_succ q n, Semiring.pow_succ (3:R) n]
    constructor
    · exact OrderedRing.mul_nonneg ih.1 (by grind)
    · rw [show q^n*q*((3:R)^n*3) = (q^n*(3:R)^n)*(3*q) by grind, hq, ih.2]
      grind

theorem weighted_uniform_graph_threshold {n : Nat} (q : R) (hq : 3*q=1) (F : C → C → Bool)
    (es : List (Edge (Fin n))) :
    8 ≤ 27 * weightedOnes F es q q q ↔ 8 * 3^n ≤ 27 * tableOnes F es := by
  rw [weightedOnes_uniform]
  have ⟨hp, he⟩ := power_uniform q hq n
  have hnon (k : Nat) : 0 ≤ (3:R)^k := by
    induction k with
    | zero => simp only [Semiring.pow_zero]; grind
    | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih (by grind)
  have hpn := hnon n
  have hc : ∀ a b : Nat, a ≤ b ↔ (NatCast.natCast a : R) ≤ (NatCast.natCast b : R) := by
    intro a b
    constructor
    · exact OrderedRing.natCast_le_natCast_of_le _ _
    · intro hh
      by_cases hg : a ≤ b
      · exact hg
      · have hb : b < a := by omega
        have hcast := OrderedRing.natCast_lt_natCast_of_lt (R := R) _ _ hb
        grind
  rw [hc]
  simp only [Semiring.natCast_mul, Semiring.natCast_pow, ← Semiring.ofNat_eq_natCast 8,
    ← Semiring.ofNat_eq_natCast 3, ← Semiring.ofNat_eq_natCast 27]
  constructor
  · intro h
    have hh := OrderedRing.mul_le_mul_of_nonneg_left h hpn
    have ha : (3:R)^n * 8 = 8 * (3:R)^n := by grind
    have hb : (3:R)^n * (27 * (q^n * (NatCast.natCast (tableOnes F es) : R))) =
        (q^n * (3:R)^n) * (27 * (NatCast.natCast (tableOnes F es) : R)) := by grind
    rw [ha,hb,he,Semiring.one_mul] at hh
    exact hh
  · intro h
    have hh := OrderedRing.mul_le_mul_of_nonneg_left h hp
    have ha : q^n * (8 * (3:R)^n) = (q^n * (3:R)^n) * 8 := by grind
    have hb : q^n * (27 * (NatCast.natCast (tableOnes F es) : R)) =
        27 * (q^n * (NatCast.natCast (tableOnes F es) : R)) := by grind
    rw [ha,hb,he,Semiring.one_mul] at hh
    exact hh

theorem weighted_graph_full_classification {n : Nat} (hn : 4 ≤ n) (m : Fin 64) (a b c : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1) :
    WeightedTableWin m n a b c ↔ (3*a=1 ∧ a=b ∧ b=c) ∧ m.val ∈ winningMasks n := by
  constructor
  · intro h
    obtain ⟨hq,h1,h2⟩ := weighted_graph_rigidity hn m a b c ha hb hc hs h
    refine ⟨⟨hq,h1,h2⟩, (winningMasks_iff hn m).mpr ?_⟩
    subst c b
    intro es he hn'
    exact (weighted_uniform_graph_threshold a hq (maskTable m.val) es).mp (h es he hn')
  · rintro ⟨⟨hq,h1,h2⟩,hm⟩
    subst c b
    intro es he hn'
    exact (weighted_uniform_graph_threshold a hq (maskTable m.val) es).mpr
      ((winningMasks_iff hn m).mp hm es he hn')

end Probability
end ViramelisI.Quadratic
