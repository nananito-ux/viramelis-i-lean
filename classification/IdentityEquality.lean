module
public import IdentityFour
public import EventLogs

@[expose] public section
namespace ViramelisI.Quadratic

set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option maxSynthPendingDepth 64
set_option synthInstance.maxHeartbeats 0

theorem twoCenter_of_count_eq {n : Nat} {es fs : List (Edge (Fin n))} (i j : Fin n)
    (h : ∀ a b, edgeCount a b es = edgeCount a b fs) :
    IsTwoCenter i j es ↔ IsTwoCenter i j fs := by
  constructor
  · intro hs
    exact ⟨(h i j).symm.trans hs.1,
      (fun a b ha hi hj hb hk => (h a b).symm.trans (hs.2.1 a b ha hi hj hb hk)),
      (fun a hai haj => (h i a).symm.trans ((hs.2.2 a hai haj).trans (h j a)))⟩
  · intro hs
    exact ⟨(h i j).trans hs.1,
      (fun a b ha hi hj hb hk => (h a b).trans (hs.2.1 a b ha hi hj hb hk)),
      (fun a hai haj => (h i a).trans ((hs.2.2 a hai haj).trans (h j a).symm))⟩

theorem degree_of_count_eq {n : Nat} {es fs : List (Edge (Fin n))} (v : Fin n)
    (he : SimpleEdges es) (hf : SimpleEdges fs)
    (h : ∀ a b, edgeCount a b es = edgeCount a b fs) :
    (neighbors v es).length = (neighbors v fs).length := by
  have hh : (neighbors v es).Perm (neighbors v fs) := by
    apply List.perm_iff_count.mpr
    intro a
    rw [neighbor_count v a es he.1, neighbor_count v a fs hf.1, h]
  exact hh.length_eq

theorem IsC4_of_count_eq {n : Nat} {es fs : List (Edge (Fin n))}
    (he : SimpleEdges es) (hf : SimpleEdges fs)
    (h : ∀ a b, edgeCount a b es = edgeCount a b fs) : IsC4 es ↔ IsC4 fs := by
  constructor
  · rintro ⟨i,j,hij,hs,hh⟩
    exact ⟨i,j,hij,(twoCenter_of_count_eq i j h).mp hs,(degree_of_count_eq i he hf h).symm.trans hh⟩
  · rintro ⟨i,j,hij,hs,hh⟩
    exact ⟨i,j,hij,(twoCenter_of_count_eq i j h).mpr hs,(degree_of_count_eq i he hf h).trans hh⟩

private instance decidableTwoCenter4 (es : List (Edge (Fin 4))) (i j : Fin 4) :
    Decidable (IsTwoCenter i j es) := by
  unfold IsTwoCenter
  infer_instance

private instance decidableC4 (es : List (Edge (Fin 4))) : Decidable (IsC4 es) := by
  unfold IsC4
  infer_instance

theorem six_identity_equality :
    ∀ a b c d e f : Bool,
      maskOnes Classification.identityMask (sixEdges a b c d e f) = 24 ↔ IsC4 (sixEdges a b c d e f) := by
  decide +kernel

theorem identity_equality_observed (es : List (Edge (Fin 4))) (hs : SimpleEdges es) :
    maskOnes Classification.identityMask es = 24 ↔ IsC4 es := by
  let p (e : Edge (Fin 4)) := decide (0 < edgeCount e.1 e.2 es)
  let fs := witnessK4.filter p
  have hperm : (es.map orient).Perm fs := fourCanonical_perm es hs
  have hFs : SimpleEdges fs := simple_filter _ _ witnessK4_simple
  have hcount (a b : Fin 4) : edgeCount a b es = edgeCount a b fs := by
    rw [← orient_preserves_count es a b]
    exact List.Perm.countP_eq (between a b) hperm
  have he : maskOnes Classification.identityMask es = maskOnes Classification.identityMask fs := by
    unfold maskOnes tableOnes
    apply roleMass_congr
    intro u
    rw [← tableSignal_orient _ (maskTable_symm _) u es, tableSignal_perm _ _ hperm]
  rw [he, IsC4_of_count_eq hs hFs hcount]
  change maskOnes Classification.identityMask (witnessK4.filter p) = 24 ↔ IsC4 (witnessK4.filter p)
  rw [four_filter_six p]
  exact six_identity_equality _ _ _ _ _ _

/-- A finite list encoding *all* optimal tables for each supported n. Its membership
    predicate is equivalent to the universal uniform-role guarantee. -/
def winningMasks (n : Nat) : List Nat :=
  if n = 4 then Classification.fourWitnessSurvivors else Classification.witnessSurvivors

theorem winningMasks_count {n : Nat} (_h : 4 ≤ n) :
    (winningMasks n).length = if n = 4 then 22 else 21 := by
  by_cases hn : n = 4
  · simp [hn, winningMasks, Classification.four_candidates_count]
  · simp [hn, winningMasks, Classification.larger_candidate_count]

theorem winningMasks_iff {n : Nat} (h : 4 ≤ n) (m : Fin 64) :
    m.val ∈ winningMasks n ↔ TableWin m.val n := by
  by_cases hn : n = 4
  · subst n
    rw [four_table_classification]
    simp [winningMasks, Classification.four_candidates_exact, m.isLt]
  · rw [large_table_classification (by omega)]
    simp [winningMasks, hn, Classification.all_larger_candidates_exact, m.isLt]

end ViramelisI.Quadratic
