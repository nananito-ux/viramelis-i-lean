module
public import PublishedBridge

@[expose] public section
namespace ViramelisI.Quadratic

open Lean.Grind
attribute [local instance] Semiring.natCast
set_option maxHeartbeats 0

section
variable {R : Type} [CommRing R]

def weightedLogMismatch {n : Nat} (F : C → C → Bool) (w w' : List (Fin n)) (a b c : R) : R :=
  Saddle.sample a b c n (fun u => if logFingerprint F w u ^^ logFingerprint F w' u then 1 else 0)

theorem weighted_log_graph {n : Nat} (F : C → C → Bool) (w w' : List (Fin n)) (a b c : R) :
    weightedLogMismatch F w w' a b c = weightedOnes F (differenceGraph w w') a b c := by
  unfold weightedLogMismatch weightedOnes
  congr 1
  funext u
  rw [show (logFingerprint F w u ^^ logFingerprint F w' u) =
    tableSignal F u (differenceGraph w w') from
    signal_filter_xor F u (edgeUniverse n) (interlaces w) (interlaces w')]

theorem weightedOnes_perm {n : Nat} (F : C → C → Bool) {es fs : List (Edge (Fin n))}
    (h : es.Perm fs) (a b c : R) :
    weightedOnes F es a b c = weightedOnes F fs a b c := by
  unfold weightedOnes
  congr 1
  funext u
  rw [tableSignal_perm F u h]

theorem weightedLogMismatch_pad {m n : Nat} (h : m ≤ n) (F : C → C → Bool)
    (w w' : List (Fin m)) (a b c : R) (hs : a+b+c=1) :
    weightedLogMismatch F (padWord h w) (padWord h w') a b c =
      weightedLogMismatch F w w' a b c := by
  rw [weighted_log_graph, weighted_log_graph,
      weightedOnes_perm F (differenceGraph_pad_perm h w w'),
      weightedOnes_castLE h a b c hs]

theorem weighted_log_c4_raw (F : Cycle.Table) (a b c : R) :
    weightedLogMismatch (Saddle.cell F) wordC4 (disjointWord 4) a b c = Cycle.raw a b c F := by
  rw [weighted_log_graph, wordC4_certificate.2.2, weighted_c4_raw]

def WeightedLogWin [LE R] (m : Fin 64) (n : Nat) (a b c : R) : Prop :=
  ∀ w w' : List (Fin n), DoubleOccurrence w → DoubleOccurrence w' → differenceGraph w w' ≠ [] →
    8 ≤ 27 * weightedLogMismatch (maskTable m.val) w w' a b c

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem weighted_uniform_log_threshold {n : Nat} (q : R) (hq : 3*q=1) (F : C → C → Bool)
    (w w' : List (Fin n)) :
    8 ≤ 27 * weightedLogMismatch F w w' q q q ↔ 8 * 3^n ≤ 27 * logMismatchCount F w w' := by
  rw [weighted_log_graph,log_mismatch_eq_graph,weighted_uniform_graph_threshold q hq]

theorem weighted_log_rigidity {n : Nat} (h : 4 ≤ n) (m : Fin 64) (a b c : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1)
    (hw : WeightedLogWin m n a b c) :
    3*a=1 ∧ a=b ∧ b=c := by
  have hp := differenceGraph_pad_perm h wordC4 (disjointWord 4)
  have he : differenceGraph (padWord h wordC4) (padWord h (disjointWord 4)) ≠ [] := by
    intro hz
    rw [hz,wordC4_certificate.2.2] at hp
    have hh := hp.length_eq
    change 0=4 at hh
    contradiction
  have hh := hw _ _ (padWord_double h _ wordC4_certificate.1)
    (padWord_double h _ wordC4_certificate.2.1) he
  rw [weightedLogMismatch_pad h _ _ _ a b c hs] at hh
  have htab : maskTable m.val = Saddle.cell (decodeTable m) := (funext fun a => funext (decodeTable_cell m a)).symm
  rw [htab,weighted_log_c4_raw,← Saddle.square 0 _ a b c hs] at hh
  exact Saddle.rigidity 0 _ a b c ha hb hc hs hh

theorem weighted_log_full_classification {n : Nat} (hn : 4 ≤ n) (m : Fin 64) (a b c : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1) :
    WeightedLogWin m n a b c ↔ (3*a=1 ∧ a=b ∧ b=c) ∧ m.val ∈ winningMasks n := by
  constructor
  · intro h
    obtain ⟨hq,h1,h2⟩ := weighted_log_rigidity hn m a b c ha hb hc hs h
    refine ⟨⟨hq,h1,h2⟩, (winningMasks_log_iff hn m).mpr ?_⟩
    subst c b
    intro w w' hW hW' hne
    exact (weighted_uniform_log_threshold a hq (maskTable m.val) w w').mp (h w w' hW hW' hne)
  · rintro ⟨⟨hq,h1,h2⟩,hm⟩
    subst c b
    intro w w' hW hW' hne
    exact (weighted_uniform_log_threshold a hq (maskTable m.val) w w').mpr
      ((winningMasks_log_iff hn m).mp hm w w' hW hW' hne)

theorem weighted_graph_upper_witness {n : Nat} (h : 4 ≤ n) (m : Fin 64) (a b c : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1) :
    ∃ es : List (Edge (Fin n)), SimpleEdges es ∧ es ≠ [] ∧
      27 * weightedOnes (maskTable m.val) es a b c ≤ 8 := by
  let es := mapEdges (Fin.castLE h) c4Edges
  refine ⟨es,simple_map (castLE_inj h) _ c4_base_simple,?_,?_⟩
  · intro hn
    have hh := congrArg List.length hn
    change 4=0 at hh
    contradiction
  · change 27 * weightedOnes (maskTable m.val) (mapEdges (Fin.castLE h) c4Edges) a b c ≤ 8
    have htab : maskTable m.val = Saddle.cell (decodeTable m) := (funext fun a => funext (decodeTable_cell m a)).symm
    rw [weightedOnes_castLE h a b c hs,htab,weighted_c4_compat _ _ _ _ hs]
    have hh := Saddle.stability 0 (decodeTable m) a b c ha hb hc hs
    have hD := Saddle.nonneg a b c
    grind

theorem weighted_log_upper_witness {n : Nat} (h : 4 ≤ n) (m : Fin 64) (a b c : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1) :
    ∃ w w' : List (Fin n), DoubleOccurrence w ∧ DoubleOccurrence w' ∧ differenceGraph w w' ≠ [] ∧
      27 * weightedLogMismatch (maskTable m.val) w w' a b c ≤ 8 := by
  let x := padWord h wordC4
  let y := padWord h (disjointWord 4)
  have hp := differenceGraph_pad_perm h wordC4 (disjointWord 4)
  refine ⟨x,y,padWord_double h _ wordC4_certificate.1,padWord_double h _ wordC4_certificate.2.1,?_,?_⟩
  · intro hz
    change differenceGraph x y = [] at hz
    change (differenceGraph x y).Perm _ at hp
    rw [hz,wordC4_certificate.2.2] at hp
    have hh := hp.length_eq
    change 0=4 at hh
    contradiction
  · change 27 * weightedLogMismatch (maskTable m.val) (padWord h wordC4) (padWord h (disjointWord 4)) a b c ≤ 8
    have htab : maskTable m.val = Saddle.cell (decodeTable m) := (funext fun a => funext (decodeTable_cell m a)).symm
    rw [weightedLogMismatch_pad h _ _ _ a b c hs,htab,weighted_log_c4_raw,← Saddle.square 0 _ a b c hs]
    have hh := Saddle.stability 0 (decodeTable m) a b c ha hb hc hs
    have hD := Saddle.nonneg a b c
    grind

theorem weighted_graph_lower_witness {n : Nat} (h : 4 ≤ n) (q : R) (hq : 3*q=1) :
    WeightedTableWin ⟨17,by decide⟩ n q q q := by
  have hq' : q+q+q=1 := by grind
  have hn := (power_uniform q hq 1).1
  have hzero : 0 ≤ q := by simpa [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul] using hn
  apply (weighted_graph_full_classification h _ q q q hzero hzero hzero hq').mpr
  refine ⟨⟨hq,rfl,rfl⟩, (winningMasks_iff h _).mpr ?_⟩
  exact predicted_win n (by decide +kernel)

theorem weighted_log_lower_witness {n : Nat} (h : 4 ≤ n) (q : R) (hq : 3*q=1) :
    WeightedLogWin ⟨17,by decide⟩ n q q q := by
  have hq' : q+q+q=1 := by grind
  have hn := (power_uniform q hq 1).1
  have hzero : 0 ≤ q := by simpa [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul] using hn
  apply (weighted_log_full_classification h _ q q q hzero hzero hzero hq').mpr
  refine ⟨⟨hq,rfl,rfl⟩, (winningMasks_iff h _).mpr ?_⟩
  exact predicted_win n (by decide +kernel)

end
end ViramelisI.Quadratic
