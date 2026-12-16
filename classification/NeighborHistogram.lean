module
public import AssignmentTrace
public import LabelSums

@[expose] public section
namespace ViramelisI.Quadratic

def labelTotal {n : Nat} (vs : List (Fin n)) (u : Fin n → C) (k : C) : K :=
  vs.foldr (fun v acc => add acc (z k (u v))) 0

def tailVertices {n : Nat} (vs : List (Fin (n+1))) : List (Fin n) :=
  vs.filterMap (Fin.cases none some)

@[simp] theorem tailVertices_zero {n : Nat} (vs : List (Fin (n+1))) :
    tailVertices (0 :: vs) = tailVertices vs := rfl

theorem tailVertices_mem {n : Nat} (v : Fin n) (vs : List (Fin (n+1))) :
    v ∈ tailVertices vs ↔ v.succ ∈ vs := by
  induction vs with
  | nil => simp [tailVertices]
  | cons a rest ih =>
    refine Fin.cases ?_ (fun _ => ?_) a
    · simpa [tailVertices, List.mem_cons, Fin.succ_ne_zero] using ih
    · simp [tailVertices, List.mem_cons, ← ih]

theorem tailVertices_nodup {n : Nat} (vs : List (Fin (n+1))) (h : vs.Nodup) :
    (tailVertices vs).Nodup := by
  induction vs with
  | nil => simp [tailVertices]
  | cons a rest ih =>
    have hh := List.nodup_cons.mp h
    revert hh
    refine Fin.cases ?_ (fun b => ?_) a
    · intro h
      simpa only [tailVertices_zero] using ih h.2
    · intro h
      change (b :: tailVertices rest).Nodup
      exact List.nodup_cons.mpr ⟨fun hm => h.1 ((tailVertices_mem b rest).mp hm), ih h.2⟩

theorem tailVertices_length {n : Nat} (vs : List (Fin (n+1))) (h : vs.Nodup) :
    vs.length = (tailVertices vs).length + if (0 : Fin (n+1)) ∈ vs then 1 else 0 := by
  induction vs with
  | nil => simp [tailVertices]
  | cons a rest ih =>
    have hh := List.nodup_cons.mp h
    revert hh
    refine Fin.cases ?_ (fun b => ?_) a
    · intro h
      have hr := ih h.2
      simp only [h.1, if_false, Nat.add_zero] at hr
      change rest.length + 1 = (tailVertices (0 :: rest)).length + 1
      rw [tailVertices_zero, hr]
    · intro h
      have hr := ih h.2
      simp only [List.length_cons, List.mem_cons, show (0 : Fin (n+1)) ≠ b.succ from Ne.symm (Fin.succ_ne_zero b), false_or]
      change rest.length + 1 =
        (b :: tailVertices rest).length + if (0 : Fin (n+1)) ∈ rest then 1 else 0
      simp only [List.length_cons]
      omega

theorem labelTotal_consRole {n : Nat} (vs : List (Fin (n+1))) (h : vs.Nodup)
    (x : C) (u : Fin n → C) (k : C) :
    labelTotal vs (Fin.cases x u) k =
      add (labelTotal (tailVertices vs) u k) (if (0 : Fin (n+1)) ∈ vs then z k x else 0) := by
  induction vs with
  | nil => simp [labelTotal, tailVertices, add_zero]
  | cons a rest ih =>
    have hh := List.nodup_cons.mp h
    revert hh
    refine Fin.cases ?_ (fun b => ?_) a
    · intro h
      have hr := ih h.2
      simp only [h.1, if_false, add_zero] at hr
      change add (labelTotal rest (Fin.cases x u) k) (z k x) = _
      rw [hr, tailVertices_zero]
      simp
    · intro h
      have hr := ih h.2
      simp only [List.mem_cons, show (0 : Fin (n+1)) ≠ b.succ from Ne.symm (Fin.succ_ne_zero b), false_or]
      change add (labelTotal rest (Fin.cases x u) k) (z k (u b)) =
        add (add (labelTotal (tailVertices rest) u k) (z k (u b)))
          (if (0 : Fin (n+1)) ∈ rest then z k x else 0)
      rw [hr, add_assoc, add_assoc, add_comm (z k (u b))]

private theorem labelTotal_empty {n : Nat} (vs : List (Fin n)) (hn : n = 0) : vs = [] := by
  subst n
  cases vs with
  | nil => rfl
  | cons a _ => exact Fin.elim0 a

theorem distinct_length_le (n : Nat) (vs : List (Fin n)) (h : vs.Nodup) : vs.length ≤ n := by
  induction n with
  | zero => simp [labelTotal_empty vs rfl]
  | succ n ih =>
    have hlen := tailVertices_length vs h
    have hw := ih _ (tailVertices_nodup _ h)
    split at hlen <;> omega

private theorem histogram_z_rotate (k : C) (f : K → Nat) (a : K) :
    f (add a (z k 0)) + f (add a (z k 1)) + f (add a (z k 2)) =
      f (add 1 a) + f (add 2 a) + f (add 3 a) := by
  have hk : ∀ j : C, j = 0 ∨ j = 1 ∨ j = 2 := by decide +kernel
  rcases hk k with rfl | rfl | rfl <;>
    simp only [show z 0 0 = 1 by decide, show z 0 1 = 2 by decide, show z 0 2 = 3 by decide,
      show z 1 0 = 2 by decide, show z 1 1 = 3 by decide, show z 1 2 = 1 by decide,
      show z 2 0 = 3 by decide, show z 2 1 = 1 by decide, show z 2 2 = 2 by decide, add_comm a] <;> omega

private theorem sum_append_nat (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-- Every distinct-coordinate projection has its true independent-label histogram. -/
theorem roleMass_labelTotal (n : Nat) (vs : List (Fin n)) (h : vs.Nodup)
    (k : C) (f : K → Nat) :
    roleMass n (fun u => f (labelTotal vs u k)) =
      3^(n-vs.length) * ((labelSums vs.length).map f).sum := by
  induction n generalizing f with
  | zero =>
    rw [labelTotal_empty vs rfl]
    simp [labelTotal, roleMass, labelSums]
  | succ n ih =>
    let w := tailVertices vs
    have hw : w.Nodup := tailVertices_nodup vs h
    have len := tailVertices_length vs h
    simp only [roleMass, labelTotal_consRole vs h]
    by_cases hz : (0 : Fin (n+1)) ∈ vs
    · have hlen : vs.length = w.length + 1 := by simpa [w, hz] using len
      have hsub : n + 1 - vs.length = n - w.length := by omega
      simp only [hz, if_true]
      rw [ih w hw (fun a => f (add a (z k 0))), ih w hw (fun a => f (add a (z k 1))),
        ih w hw (fun a => f (add a (z k 2)))]
      rw [hsub, hlen]
      simp only [labelSums, List.map_append, List.map_map, sum_append_nat, ← Nat.mul_add]
      congr 1
      -- Reassemble the three shifted histograms pointwise.
      generalize labelSums w.length = xs
      induction xs with
      | nil => rfl
      | cons a xs hi =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply] at *
        have ha := histogram_z_rotate k f a
        omega
    · have hlen : vs.length = w.length := by simpa [w, hz] using len
      have hwlen : w.length ≤ n := by
        exact distinct_length_le n w hw
      have hsub : n + 1 - vs.length = (n - w.length) + 1 := by omega
      simp only [hz, if_false, add_zero]
      rw [ih w hw, hsub, hlen, Nat.pow_succ]
      simp [Nat.mul_assoc, Nat.mul_comm]
      omega

end ViramelisI.Quadratic
