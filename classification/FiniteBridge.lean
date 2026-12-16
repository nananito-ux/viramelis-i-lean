module
public import SharpExamples
public import FourWitnesses

@[expose] public section
namespace ViramelisI.Quadratic

def tableSignal {V : Type} (F : C → C → Bool) (u : V → C) (es : List (Edge V)) : Bool :=
  es.foldr (fun e b => b ^^ F (u e.1) (u e.2)) false

def tableOnes {n : Nat} (F : C → C → Bool) (es : List (Edge (Fin n))) : Nat :=
  roleMass n (fun u => (tableSignal F u es).toNat)

def maskTable (m : Nat) (x y : C) : Bool := Classification.entry m x.val y.val
def maskOnes {n : Nat} (m : Nat) (es : List (Edge (Fin n))) : Nat := tableOnes (maskTable m) es

theorem signal_gauge {n : Nat} (k : C) (g : Option C) (eps : Bool) (es : List (Edge (Fin n))) :
    tableOnes (gauge k g eps) es = graphOnes k g eps es := rfl

theorem tableSignal_map {V W : Type} (f : V → W) (F : C → C → Bool) (u : W → C)
    (es : List (Edge V)) :
    tableSignal F u (mapEdges f es) = tableSignal F (u ∘ f) es := by
  induction es with
  | nil => rfl
  | cons a rest ih =>
    change (tableSignal F u (mapEdges f rest) ^^ F (u (f a.1)) (u (f a.2))) = _
    rw [ih]
    rfl

theorem roleMass_const (n a : Nat) : roleMass n (fun _ => a) = a * 3^n := by
  have hh := roleMass_mul n a (fun _ => 1)
  simpa only [Nat.mul_one, roleMass_one] using hh

theorem roleMass_castLE {m n : Nat} (h : m ≤ n) (f : (Fin m → C) → Nat) :
    roleMass n (fun u => f (u ∘ Fin.castLE h)) = 3^(n-m) * roleMass m f := by
  induction m generalizing n with
  | zero =>
    have h0 (u : Fin n → C) : u ∘ Fin.castLE h = fun i => Fin.elim0 i := by
      funext i; exact Fin.elim0 i
    simp only [h0, Nat.sub_zero, roleMass_const, roleMass, Nat.mul_comm]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h' : m ≤ n := by omega
      have hh (u : Fin n → C) (c : C) :
          (Fin.cases c u) ∘ Fin.castLE h = Fin.cases c (u ∘ Fin.castLE h') := by
        funext i
        refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
      simp only [roleMass, hh, show (0 : C).val = 0 by rfl, show (1 : C).val = 1 by rfl, show (2 : C).val = 2 by rfl]
      rw [ih h' (fun u => f (Fin.cases 0 u)), ih h' (fun u => f (Fin.cases 1 u)),
        ih h' (fun u => f (Fin.cases 2 u))]
      rw [show n+1-(m+1) = n-m by omega]
      simp only [Nat.mul_add]

theorem tableOnes_castLE {m n : Nat} (h : m ≤ n) (F : C → C → Bool)
    (es : List (Edge (Fin m))) :
    tableOnes F (mapEdges (Fin.castLE h) es) = 3^(n-m) * tableOnes F es := by
  simp only [tableOnes, tableSignal_map]
  exact roleMass_castLE h (fun u => (tableSignal F u es).toNat)

theorem maskOnes_castLE {m n : Nat} (h : m ≤ n) (a : Nat) (es : List (Edge (Fin m))) :
    maskOnes a (mapEdges (Fin.castLE h) es) = 3^(n-m) * maskOnes a es := tableOnes_castLE h _ _

private theorem sum_append_nat (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem roleMass_ofFn (n : Nat) (f : List Nat → Nat) :
    roleMass n (fun u => f (List.ofFn (fun j => (u j).val))) = ((Classification.roles n).map f).sum := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have hh (c : C) (u : Fin n → C) :
        (List.ofFn (fun j : Fin (n+1) => ((Fin.cases (motive := fun _ => C) c u j) : C).val)) =
          c.val :: List.ofFn (fun j => (u j).val) := by
      simp only [List.ofFn_succ, Fin.cases_zero, Fin.cases_succ]
    simp only [roleMass, hh, show (0 : C).val = 0 by rfl, show (1 : C).val = 1 by rfl, show (2 : C).val = 2 by rfl]
    rw [ih (fun l => f (0::l)), ih (fun l => f (1::l)), ih (fun l => f (2::l))]
    simp [Classification.roles, List.map_append, List.map_map, sum_append_nat, Function.comp_def, Nat.add_assoc]

def natEdges {n : Nat} (es : List (Edge (Fin n))) : Classification.Graph :=
  es.map (fun e => (e.1.val,e.2.val))

theorem detect_ofFn {n : Nat} (m : Nat) (es : List (Edge (Fin n))) (u : Fin n → C) :
    Classification.detect m (natEdges es) (List.ofFn (fun j => (u j).val)) =
      tableSignal (maskTable m) u es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨i,j⟩ := e
    change (Classification.detect m (natEdges rest) _ ^^
      Classification.entry m ((List.ofFn (fun j => (u j).val))[i.val]?.getD 0)
                              ((List.ofFn (fun j => (u j).val))[j.val]?.getD 0)) = _
    rw [ih]
    have hi : ((List.ofFn (fun j => (u j).val))[i.val]?.getD 0) = (u i).val := by
      rw [List.getElem?_ofFn]
      simp [i.isLt]
    have hj : ((List.ofFn (fun j => (u j).val))[j.val]?.getD 0) = (u j).val := by
      rw [List.getElem?_ofFn]
      simp [j.isLt]
    rw [hi,hj]
    rfl

theorem maskOnes_agrees_finite {n : Nat} (m : Nat) (es : List (Edge (Fin n))) :
    maskOnes m es = Classification.detections m n (natEdges es) := by
  have hm := roleMass_ofFn n (fun xs => (Classification.detect m (natEdges es) xs).toNat)
  simp only [detect_ofFn] at hm
  rw [maskOnes, tableOnes, hm]
  unfold Classification.detections
  generalize Classification.roles n = l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    cases Classification.detect m (natEdges es) x <;> simp [Bool.toNat, Nat.add_comm]

def gaugeParam (q : Fin 4) : Option C :=
  if q.val = 0 then none else some ⟨q.val-1, by omega⟩

def gaugeMask (k : C) (q : Fin 4) (eps : Bool) : Nat :=
  Classification.tableMask (Classification.gauge k.val ((gaugeParam q).map Fin.val) eps)

theorem gaugeMask_correct (k : C) (q : Fin 4) (eps : Bool) :
    maskTable (gaugeMask k q eps) = gauge k (gaugeParam q) eps := by
  funext x y
  revert k q eps x y
  decide +kernel

theorem predicted_gaugeMask (m : Fin 64) :
    Classification.predicted.contains m.val = true ↔
      ∃ (k : C) (q : Fin 4) (eps : Bool),
        GaugeAdmissible k (gaugeParam q) eps ∧ m.val = gaugeMask k q eps := by
  revert m
  unfold GaugeAdmissible
  decide +kernel

end ViramelisI.Quadratic
