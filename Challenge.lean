module
public import Std

/-!
# Three Roles and One Bit
Viktor Diakin • hexagon:2611.00604 • CC BY 4.0

This file is the statement specification for Comparator. All four proofs are
in the separately built Solution module. See README.md for the graph encoding
and the derivation of the minimax value from the saddle inequalities.
-/
@[expose] public section
namespace Eight
/-- The three labels, with addition modulo three. -/
abbrev C := Fin 3
/-- A parity mask for the three labels. -/
structure Mask where
  a : Bool
  b : Bool
  c : Bool
/-- Read one coordinate of a parity mask. -/
def get (m : Mask) (i : C) := if i=0 then m.a else if i=1 then m.b else m.c
/-- A graph with one distinguished edge. Its ends are implicit. The left
and right lists are their other neighbours, and rest contains the other
edges. List each edge of a simple graph once. The result also allows
repetitions, with parity counting multiplicity. -/
structure Graph (V : Type) where
  left : List V
  right : List V
  rest : List (V × V)
/-- Prepend a label to a coloring of n vertices. -/
def push (x : C) (f : Fin n → C) : Fin (n+1) → C := Fin.cases x f
end Eight

namespace Cycle
open Lean.Grind
variable {R : Type} [CommRing R]
/-- Symmetric table, in the order 00, 01, 02, 11, 12, 22. -/
structure Table where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
/-- Lookup for indices 0,1,2. Larger indices are never sampled. -/
def entry (F : Table) (i j : Nat) : Bool :=
  match i,j with
  | 0,0 => F.a
  | 0,1 | 1,0 => F.b
  | 0,_ | _,0 => F.c
  | 1,1 => F.d
  | 1,_ | _,1 => F.e
  | _,_ => F.f
/-- Weighted sum over one role. -/
def draw (a b c : R) (h : Nat → R) := a*h 0 + b*h 1 + c*h 2
/-- Detection mass of the four-cycle, with opposite pairs i,j and k,l. -/
def raw (a b c : R) (F : Table) :=
  draw a b c fun i => draw a b c fun j =>
  draw a b c fun k => draw a b c fun l =>
  if entry F i k ^^ entry F i l ^^ entry F j k ^^ entry F j l then 1 else 0
/-- Four times the sum of the three fourth powers of weight differences. -/
def deficit (a b c : R) : R := 4*((a-b)^4+(a-c)^4+(b-c)^4)
-- Nonnegative coefficient certificates after u=a-b, v=b-c, w=c.
end Cycle

namespace Saddle
open Eight Cycle Lean.Grind
variable {R : Type} [CommRing R] {n : Nat}
/-- The bit is one exactly when the labels sum to zero modulo three. -/
def canonical : Table := ⟨true,false,false,false,true,false⟩
/-- Evaluate the symmetric table on two labels. -/
def cell (F : Table) (i j : C) := entry F i.val j.val
/-- XOR over a list. -/
def foldBit {A : Type} (xs : List A) (f : A → Bool) :=
  xs.foldr (fun i b => b ^^ f i) false
/-- Parity over the chosen edge, incident edges and remaining edges. -/
def signal (G : Graph (Fin n)) (F : Table) (f : Fin n → C) (x y : C) : Bool :=
  cell F x y ^^ foldBit G.left (fun i => cell F x (f i)) ^^
    foldBit G.right (fun i => cell F y (f i)) ^^
    foldBit G.rest (fun e => cell F (f e.1) (f e.2))
/-- Expectation of a function of one label for normalized weights. -/
def pick (a b c : R) (h : C → R) := a*h 0+b*h 1+c*h 2
/-- Product measure on all n ordinary vertices, for normalized weights. -/
def sample (a b c : R) : (n : Nat) → ((Fin n → C) → R) → R
  | 0, h => h Fin.elim0
  | k+1, h => pick a b c fun x => sample a b c k fun f => h (push x f)
-- Independent draws on all vertices. Weights sum to one in probability statements.
/-- Detection probability over all n+2 vertices for normalized nonnegative weights. -/
def prob (G : Graph (Fin n)) (F : Table) (a b c : R) : R :=
  sample a b c n fun f => pick a b c fun x => pick a b c fun y =>
    if signal G F f x y then 1 else 0
/-- The four-cycle with m isolated vertices. The extra edges are x0, y1 and 10. -/
def four (m : Nat) : Graph (Fin (m+2)) :=
  ⟨[0],[1],[(1,0)]⟩
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

/-- On m+4 vertices the uniform canonical strategy and the cycle witness form a saddle point of value 8/27. -/
theorem minimax (m : Nat) (q : R) (hq : 3*q=1) :
    (∀ G : Graph (Fin (m+2)), 8 ≤ 27 * prob G canonical q q q) ∧
    (∀ (F : Table) (a b c : R), 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c=1 →
        27 * prob (four m) F a b c ≤ 8) ∧
    27 * prob (four m) canonical q q q = 8 := by sorry

/-- The cycle bounds the guarantee with an explicit penalty for nonuniformity. -/
theorem stability (m : Nat) (F : Table) (a b c : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1) :
    27 * prob (four m) F a b c + deficit a b c ≤ 8 := by sorry

/-- Reaching the value against the cycle requires equal weights. -/
theorem rigidity (m : Nat) (F : Table) (a b c : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1)
    (win : 8 ≤ 27 * prob (four m) F a b c) :
    3*a = 1 ∧ a=b ∧ b=c := by sorry

/-- No larger coefficient than four works for this quartic penalty. -/
theorem bestConstant (k : R)
    (h : ∀ (F : Table) (a b c : R), 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c=1 →
      27 * raw a b c F + k*((a-b)^4+(a-c)^4+(b-c)^4) ≤ 8) : k ≤ 4 := by sorry
end Saddle
