module
public import EventLogs

@[expose] public section
namespace ViramelisI.Quadratic

def freshVertices (m n : Nat) : List (Fin n) :=
  (dedupList (vertexUniverse n)).filter (fun v => decide (m ≤ v.val))

def paired {n : Nat} (l : List (Fin n)) : List (Fin n) := l.flatMap (fun x => [x,x])

def padWord {m n : Nat} (h : m ≤ n) (w : List (Fin m)) : List (Fin n) :=
  w.map (Fin.castLE h) ++ paired (freshVertices m n)

def pairProj {n : Nat} (a b : Fin n) (w : List (Fin n)) : List (Fin n) :=
  w.filter (fun v => v == a || v == b)

theorem mem_fresh {m n : Nat} (x : Fin n) :
    x ∈ freshVertices m n ↔ m ≤ x.val := by simp [freshVertices, mem_dedupList, mem_vertexUniverse]

theorem fresh_nodup (m n : Nat) : (freshVertices m n).Nodup :=
  List.Nodup.sublist List.filter_sublist (dedupList_nodup _)

theorem castLE_range {m n : Nat} (h : m ≤ n) (a : Fin n) :
    (∃ i : Fin m, Fin.castLE h i = a) ↔ a.val < m := by
  constructor
  · rintro ⟨i,rfl⟩; exact i.isLt
  · intro ha
    exact ⟨⟨a.val,ha⟩, Fin.eq_of_val_eq rfl⟩

theorem pairProj_paired {n : Nat} (a b : Fin n) (l : List (Fin n)) :
    pairProj a b (paired l) = paired (pairProj a b l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hp : paired (x::l) = x::x::paired l := rfl
    by_cases h : (x == a || x == b) = true
    · simpa [pairProj, paired, h] using ih
    · simpa [pairProj, paired, h] using ih

theorem paired_nonempty_suffix {n : Nat} {l : List (Fin n)} (h : l ≠ []) :
    ∃ (xs : List (Fin n)) (x : Fin n), paired l = xs ++ [x,x] := by
  induction l with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨[],a,rfl⟩
    | cons b rest =>
      obtain ⟨xs,x,hh⟩ := ih (by simp)
      refine ⟨a::a::xs,x,?_⟩
      change a::a::paired (b::rest) = _
      rw [hh]
      rfl

private theorem suffix_not_alternating {n : Nat} (a b x : Fin n) (h : a ≠ b)
    (l : List (Fin n)) : l ++ [x,x] ≠ [a,b,a,b] := by
  intro hh
  have hr := congrArg List.reverse hh
  simp at hr
  have hx : x=b ∧ x=a := ⟨hr.1, hr.2.1⟩
  exact h (hx.2.symm.trans hx.1)

theorem pairProj_append {n : Nat} (a b : Fin n) (x y : List (Fin n)) :
    pairProj a b (x++y) = pairProj a b x ++ pairProj a b y := by
  simp [pairProj]

theorem interlaces_pad_fresh {m n : Nat} (h : m ≤ n) (w : List (Fin m)) (a b : Fin n)
    (hab : a ≠ b) (hf : m ≤ a.val ∨ m ≤ b.val) :
    interlaces (padWord h w) (a,b) = false := by
  have hh : pairProj a b (freshVertices m n) ≠ [] := by
    intro hz
    rcases hf with ha | hb
    · have hM : a ∈ pairProj a b (freshVertices m n) := by
        apply List.mem_filter.mpr
        exact ⟨(mem_fresh (m:=m) a).mpr ha, by simp⟩
      rw [hz] at hM
      contradiction
    · have hM : b ∈ pairProj a b (freshVertices m n) := by
        apply List.mem_filter.mpr
        exact ⟨(mem_fresh (m:=m) b).mpr hb, by simp⟩
      rw [hz] at hM
      contradiction
  obtain ⟨xs,x,hxs⟩ := paired_nonempty_suffix hh
  have hP : pairProj a b (padWord h w) =
      (pairProj a b (List.map (Fin.castLE h) w) ++ xs) ++ [x,x] := by
    rw [padWord, pairProj_append, pairProj_paired, hxs, List.append_assoc]
  change decide (pairProj a b (padWord h w) = [a,b,a,b] ∨ pairProj a b (padWord h w) = [b,a,b,a]) = false
  rw [hP]
  exact decide_eq_false_iff_not.mpr (fun hh => hh.elim (suffix_not_alternating a b x hab _) (suffix_not_alternating b a x (Ne.symm hab) _))

theorem pairProj_map_old {m n : Nat} (h : m ≤ n) (a b : Fin m) (w : List (Fin m)) :
    pairProj (Fin.castLE h a) (Fin.castLE h b) (w.map (Fin.castLE h)) =
      (pairProj a b w).map (Fin.castLE h) := by
  let f := Fin.castLE h
  have hf (x y : Fin m) : f x = f y ↔ x=y := ⟨fun h => castLE_inj ‹m ≤ n› h,congrArg f⟩
  induction w with
  | nil => rfl
  | cons x rest ih =>
    by_cases he : x = a ∨ x = b
    · simpa [pairProj, hf, he, f] using ih
    · simpa [pairProj, hf, he, f] using ih

private theorem pairProj_fresh_old {m n : Nat} (h : m ≤ n) (a b : Fin m) :
    pairProj (Fin.castLE h a) (Fin.castLE h b) (freshVertices m n) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨hm,hc⟩ := List.mem_filter.mp hv
  have hh := (mem_fresh (m:=m) v).mp hm
  have he : v = Fin.castLE h a ∨ v = Fin.castLE h b := by simpa using hc
  rcases he with rfl | rfl
  · exact (Nat.not_le_of_lt a.isLt) hh
  · exact (Nat.not_le_of_lt b.isLt) hh

private theorem map_inj {V W : Type} (f : V → W) (h : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro a b hh
  induction a generalizing b with
  | nil => simpa using hh
  | cons x xs ih =>
    cases b with
    | nil => simp at hh
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hh
      rw [h hh.1, ih hh.2]

theorem interlaces_pad_old {m n : Nat} (h : m ≤ n) (w : List (Fin m)) (a b : Fin m) :
    interlaces (padWord h w) (Fin.castLE h a,Fin.castLE h b) = interlaces w (a,b) := by
  let f := Fin.castLE h
  have hP : pairProj (f a) (f b) (padWord h w) = (pairProj a b w).map f := by
    rw [padWord, pairProj_append, pairProj_map_old, pairProj_paired, pairProj_fresh_old]
    simp [paired, f]
  change decide (pairProj (f a) (f b) (padWord h w) = [f a,f b,f a,f b] ∨
      pairProj (f a) (f b) (padWord h w) = [f b,f a,f b,f a]) =
      decide (pairProj a b w = [a,b,a,b] ∨ pairProj a b w = [b,a,b,a])
  rw [hP]
  have hI : Function.Injective (List.map f) := map_inj f (castLE_inj h)
  have he (l l' : List (Fin m)) : l.map f = l'.map f ↔ l=l' := ⟨fun h => hI h,congrArg _⟩
  change decide ((pairProj a b w).map f = [a,b,a,b].map f ∨
      (pairProj a b w).map f = [b,a,b,a].map f) = _
  simp only [he]

private theorem count_paired {n : Nat} (a : Fin n) (l : List (Fin n)) :
    (paired l).count a = 2 * l.count a := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    change (x::x::paired rest).count a = 2 * (x::rest).count a
    by_cases h : x = a <;> simp [h,ih] <;> omega

theorem padWord_double {m n : Nat} (h : m ≤ n) (w : List (Fin m))
    (hw : DoubleOccurrence w) : DoubleOccurrence (padWord h w) := by
  intro a
  rw [padWord, List.count_append, count_paired]
  by_cases ha : a.val < m
  · obtain ⟨i,rfl⟩ := (castLE_range h a).mpr ha
    have hz : (freshVertices m n).count (Fin.castLE h i) = 0 := List.count_eq_zero.mpr
      (fun he => (Nat.not_le_of_lt i.isLt) ((mem_fresh (m:=m) (Fin.castLE h i)).mp he))
    have hh : (w.map (Fin.castLE h)).count (Fin.castLE h i) = w.count i := by
      rw [List.count_eq_countP,List.countP_map,List.count_eq_countP]
      apply List.countP_congr
      intro x _
      exact ⟨fun hh => beq_iff_eq.mpr (castLE_inj h (beq_iff_eq.mp hh)),
        fun hh => beq_iff_eq.mpr (congrArg _ (beq_iff_eq.mp hh))⟩
    rw [hz,hh,hw]
  · have hM : a ∈ freshVertices m n := (mem_fresh (m:=m) a).mpr (by omega)
    have hpos := List.count_pos_iff.mpr hM
    have h1 := (List.nodup_iff_count.mp (fresh_nodup m n)) a
    have h0 : (w.map (Fin.castLE h)).count a = 0 := by
      apply List.count_eq_zero.mpr
      intro hh
      obtain ⟨i,hi,hx⟩ := List.mem_map.mp hh
      exact ha ((castLE_range h a).mp ⟨i,hx⟩)
    omega

end ViramelisI.Quadratic
