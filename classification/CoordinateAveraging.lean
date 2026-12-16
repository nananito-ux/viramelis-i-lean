module
public import AssignmentTrace

@[expose] public section
namespace ViramelisI.Quadratic

def roleSet {n : Nat} (v : Fin n) (r : C) (u : Fin n → C) : Fin n → C :=
  fun i => if i = v then r else u i

private theorem roleSet_zero_cases {n : Nat} (x r : C) (u : Fin n → C) :
    roleSet 0 r (Fin.cases x u) = Fin.cases r u := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp [roleSet, Fin.succ_ne_zero]

private theorem roleSet_succ_cases {n : Nat} (v : Fin n) (x r : C) (u : Fin n → C) :
    roleSet v.succ r (Fin.cases x u) = Fin.cases x (roleSet v r u) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hh : (0 : Fin (n+1)) ≠ v.succ := Ne.symm (Fin.succ_ne_zero v)
    simp [roleSet, hh]
  · simp [roleSet]

/-- Overwriting any fixed coordinate by all three values triples total mass. -/
theorem roleMass_coordinate {n : Nat} (v : Fin n) (f : (Fin n → C) → Nat) :
    roleMass n (fun u => f (roleSet v 0 u) + f (roleSet v 1 u) + f (roleSet v 2 u)) =
      3 * roleMass n f := by
  induction n with
  | zero => exact Fin.elim0 v
  | succ n ih =>
    refine Fin.cases ?_ (fun w => ?_) v
    · simp only [roleMass, roleSet_zero_cases, roleMass_add]
      omega
    · simp only [roleMass, roleSet_succ_cases]
      rw [ih w (fun u => f (Fin.cases 0 u)), ih w (fun u => f (Fin.cases 1 u)),
        ih w (fun u => f (Fin.cases 2 u))]
      omega

end ViramelisI.Quadratic
