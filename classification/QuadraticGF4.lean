module
public import Std

@[expose] public section
namespace ViramelisI.Quadratic

abbrev K := Fin 4
abbrev C := Fin 3

def add (x y : K) : K := ⟨(x.val ^^^ y.val) % 4, by omega⟩
def omegaPow (a : C) : K := ⟨a.val + 1, by omega⟩
def mul (x y : K) : K :=
  if x.val = 0 ∨ y.val = 0 then 0
  else omegaPow (⟨(x.val+y.val+1)%3, by omega⟩ : C)
def square (x : K) : K := mul x x
def trace (x : K) : Bool := x.val ≥ 2

def z (k x : C) : K := omegaPow (x - (k+k))
def t (k : C) (g : Option C) : K :=
  match g with
  | none => 0
  | some j => omegaPow (k+k-j)
def gauge (k : C) (g : Option C) (eps : Bool) (x y : C) : Bool :=
  decide (x+y=k) ^^ decide (g = some x) ^^ decide (g = some y) ^^ eps

theorem trace_add (x y : K) : trace (add x y) = (trace x ^^ trace y) := by
  revert x y
  decide +kernel

theorem trace_square (x : K) : trace (square x) = trace x := by
  revert x
  decide +kernel

theorem base_edge (k x y : C) :
    decide (x+y=k) = (!trace (mul (z k x) (z k y))) := by
  revert k x y
  decide +kernel

theorem gauge_pair (k : C) (g : Option C) (x y : C) :
    (decide (g = some x) ^^ decide (g = some y)) =
     trace (add (mul (square (t k g)) (square (z k x)))
                (mul (square (t k g)) (square (z k y)))) := by
  cases g with
  | none => revert k x y; decide +kernel
  | some j => revert k j x y; decide +kernel

theorem edge_identity (k : C) (g : Option C) (eps : Bool) (x y : C) :
    gauge k g eps x y =
      (!eps ^^ trace (add (mul (z k x) (z k y))
        (add (mul (square (t k g)) (square (z k x)))
             (mul (square (t k g)) (square (z k y)))))) := by
  cases g with
  | none => revert k eps x y; decide +kernel
  | some j => revert k eps j x y; decide +kernel

abbrev Edge (V : Type) := V × V

def edgeForm {V : Type} (k : C) (g : Option C) (u : V → C) (e : Edge V) : K :=
  let x := z k (u e.1)
  let y := z k (u e.2)
  let d := square (t k g)
  add (mul x y) (add (mul d (square x)) (mul d (square y)))

def graphSignal {V : Type} (k : C) (g : Option C) (eps : Bool)
    (u : V → C) (es : List (Edge V)) : Bool :=
  es.foldr (fun e acc => acc ^^ gauge k g eps (u e.1) (u e.2)) false

def graphForm {V : Type} (k : C) (g : Option C) (u : V → C) (es : List (Edge V)) : K :=
  es.foldr (fun e acc => add acc (edgeForm k g u e)) 0

def constantTerm (eps : Bool) (n : Nat) : Bool := !eps && (n % 2 == 1)

private theorem constant_succ (eps : Bool) (n : Nat) :
    constantTerm eps (n+1) = (constantTerm eps n ^^ !eps) := by
  have he : n%2 = 0 ∨ n%2 = 1 := by omega
  obtain h | h := he
  · have hh : (n+1)%2 = 1 := by omega
    cases eps <;> simp [constantTerm, h, hh]
  · have hh : (n+1)%2 = 0 := by omega
    cases eps <;> simp [constantTerm, h, hh]

private theorem xor_regroup (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem graph_signal_trace {V : Type} (k : C) (g : Option C) (eps : Bool)
    (u : V → C) (es : List (Edge V)) :
    graphSignal k g eps u es = (constantTerm eps es.length ^^ trace (graphForm k g u es)) := by
  induction es with
  | nil => cases eps <;> rfl
  | cons e es ih =>
    change (graphSignal k g eps u es ^^ gauge k g eps (u e.1) (u e.2)) =
      (constantTerm eps (es.length+1) ^^ trace (add (graphForm k g u es) (edgeForm k g u e)))
    rw [ih, trace_add, constant_succ]
    have he : gauge k g eps (u e.1) (u e.2) = (!eps ^^ trace (edgeForm k g u e)) :=
      edge_identity k g eps (u e.1) (u e.2)
    rw [he, xor_regroup]

end ViramelisI.Quadratic
