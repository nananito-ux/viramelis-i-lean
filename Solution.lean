/-
Three Roles and One Bit: All Optimal Tables and Equality Graphs
VIRAMELIS I • Viktor Diakin • hexagon:2611.00604 • December 2026 revision
Lean 4.36.0 • Std only • run: lean Solution.lean
Author: Viktor Diakin, ORCID 0009-0005-9821-6604. CC BY 4.0.
Original Lean development: OpenAI ChatGPT GPT-6.3 Astra (Light).
Audit, weighted model and sharp stability: GPT-6.3 Astra (Extra High).
Model settings are recorded as reported by the submitting author.

Start with Saddle.minimax, Saddle.stability, Saddle.rigidity and Saddle.bestConstant.
The variables in Saddle.minimax are the number m of isolated vertices in the
cycle witness and a scalar q with 3*q=1. The graphs have m+4 vertices.
A chosen edge has two named endpoints. The rest are indexed by Fin (m+2).
To encode a simple graph, list each remaining edge once in its appropriate
class as described in Eight.Graph. The lower bound even allows arbitrary lists.
The choice and naming of the edge in an abstract graph are outside this model.
Table classification, all equality graphs, the second weight and the transfer
to double-occurrence words are outside the scope of this development.
-/
module
public import Std
@[expose] public section
namespace Eight
abbrev C := Fin 3
def bit (x y t : C) : Bool := decide (x+y=t)
structure Mask where
  a : Bool
  b : Bool
  c : Bool
def get (m : Mask) (i : C) := if i=0 then m.a else if i=1 then m.b else m.c
def flip (m : Mask) (i : C) : Mask :=
  ⟨m.a ^^ decide (i=0), m.b ^^ decide (i=1), m.c ^^ decide (i=2)⟩
theorem get_flip (m : Mask) (i j : C) :
    get (flip m i) j = (get m j ^^ decide (i=j)) := by
  revert i j
  cases m with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide
def sum3 (f : C → Nat) := f 0 + f 1 + f 2
def block (l r s : Mask) := sum3 fun t => sum3 fun x => sum3 fun y =>
  (bit x y t ^^ get l (t-x) ^^ get r (t-y) ^^ get s t).toNat
set_option maxHeartbeats 0
set_option maxRecDepth 10000
-- The nine bits of the three masks give 512 cases. Each block has 27 entries.
theorem localBound (l r s : Mask) : 8 ≤ block l r s := by
  cases l with | mk a b c =>
   cases r with | mk d e f =>
    cases s with | mk g h i =>
     cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
       cases g <;> cases h <;> cases i <;> decide +kernel

variable {V : Type}
def parity {A : Type} (xs : List A) (f : A → C) (t : C) : Bool :=
  xs.foldr (fun i b => b ^^ decide (f i = t)) false
def mask {A : Type} (xs : List A) (f : A → C) : Mask :=
  xs.foldr (fun i m => flip m (f i)) ⟨false,false,false⟩
theorem readMask {A : Type} (xs : List A) (f : A → C) (t : C) :
    get (mask xs f) t = parity xs f t := by
  induction xs with
  | nil => unfold mask parity; simp [get]
  | cons i xs ih => change get (flip (mask xs f) (f i)) t = _
                    rw [get_flip, ih]; rfl

-- Distinguished edge xy, its two neighbourhoods and remaining edges.
structure Graph (V : Type) where
  left : List V
  right : List V
  rest : List (V × V)
def hit (G : Graph V) (f : V → C) (x y : C) :=
  (bit x y 0 ^^ parity G.left (fun i => x+f i) 0 ^^
    parity G.right (fun i => y+f i) 0 ^^
    parity G.rest (fun e => f e.1 + f e.2) 0).toNat
def shift (f : V → C) (t : C) := fun i => f i + t
theorem translate {A : Type} (xs : List A) (f g : A → C) (t : C)
    (h : ∀ i, decide (f i = 0) = decide (g i = t)) :
    parity xs f 0 = get (mask xs g) t := by
  rw [readMask]
  unfold parity
  simp only [h]
theorem shifted (G : Graph V) (f : V → C) (t x y : C) :
    hit G (shift f t) (x+t) (y+t) =
    (bit x y t ^^ get (mask G.left f) (t-x) ^^ get (mask G.right f) (t-y) ^^
      get (mask G.rest (fun e => f e.1 + f e.2)) t).toNat := by
  have pair : ∀ x y t : C, decide (x+t+(y+t)=0) = decide (x+y=t) := by decide
  have one : ∀ x y t : C, decide (x+t+(y+t)=0) = decide (y=t-x) := by decide
  unfold hit shift bit
  rw [pair, translate G.left _ f (t-x) (fun i => one x (f i) t),
    translate G.right _ f (t-y) (fun i => one y (f i) t),
    translate G.rest _ (fun e => f e.1 + f e.2) t (fun e => pair _ _ _)]
variable {n : Nat}
def push (x : C) (f : Fin n → C) : Fin (n+1) → C := Fin.cases x f
def total : (n : Nat) → ((Fin n → C) → Nat) → Nat
 | 0, h => h Fin.elim0
 | k+1, h => sum3 fun x => total k fun f => h (push x f)

theorem rotate (h : C → Nat) (t : C) :
    sum3 (fun x => h (x+t)) = sum3 h := by
  have ht : t=0 ∨ t=1 ∨ t=2 := (by decide : ∀ t : C, t=0 ∨ t=1 ∨ t=2) t
  rcases ht with rfl|rfl|rfl
  · rfl
  · change h 1 + h 2 + h 0 = h 0 + h 1 + h 2
    omega
  · change h 2 + h 0 + h 1 = h 0 + h 1 + h 2
    omega

theorem invariant (t : C) (h : (Fin n → C) → Nat) :
    total n (fun f => h (shift f t)) = total n h := by
  induction n with
  | zero =>
    have e : shift (Fin.elim0 : Fin 0 → C) t = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [total,e]
  | succ k ih =>
    have e (x : C) (f : Fin k → C) : shift (push x f) t = push (x+t) (shift f t) := by
      funext i
      cases i using Fin.cases <;> rfl
    simp only [total,e]
    rw [← rotate (fun x => total k fun f => h (push x f)) t]
    exact congrArg sum3 (funext fun x => ih (fun f => h (push (x+t) f)))

theorem count3 (h : C → (Fin n → C) → Nat)
    (bound : ∀ f, 8 ≤ sum3 (fun t => h t f)) :
    8*3^n ≤ sum3 (fun t => total n (h t)) := by
  induction n with
  | zero => exact bound Fin.elim0
  | succ k ih =>
    have step (x : C) := ih (fun t f => h t (push x f)) (fun f => bound (push x f))
    have a := step 0
    have b := step 1
    have c := step 2
    simp only [total,sum3,Nat.pow_succ] at a b c ⊢
    omega

def hits (G : Graph (Fin n)) (f : Fin n → C) :=
  sum3 fun x => sum3 fun y => hit G f x y

theorem lower (G : Graph (Fin n)) :
    8*3^(n+2) ≤ 27 * total n (hits G) := by
  have b (f : Fin n → C) : 8 ≤ sum3 (fun t => hits G (shift f t)) := by
    have e (t : C) : hits G (shift f t) =
        sum3 (fun x => sum3 fun y => hit G (shift f t) (x+t) (y+t)) := by
      unfold hits
      rw [← rotate (fun x => sum3 fun y => hit G (shift f t) x y) t]
      exact congrArg sum3 (funext fun x => (rotate _ t).symm)
    simp only [e,shifted]
    exact localBound _ _ _
  have h := count3 (fun t f => hits G (shift f t)) b
  simp only [invariant,sum3] at h
  simp only [Nat.pow_succ]
  omega
#print axioms lower
end Eight
namespace Cycle
open Lean.Grind
set_option maxHeartbeats 0
set_option maxRecDepth 8000
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
theorem plus {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a+b := by grind
-- The three pairs are 01, 02, 12. The last row/column is the XOR of the first two.
def mass (a b c : R) (p q r : Bool) : R :=
  let x := a*b
  let y := a*c
  let z := b*c
  4 * ((if p then x*x else 0) + (if q then 2*x*y else 0) +
       (if p ^^ q then 2*x*z else 0) + (if r then y*y else 0) +
       (if q ^^ r then 2*y*z else 0) + (if p ^^ r then z*z else 0))

theorem ceiling (u v w : R) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (p q r : Bool) :
    0 ≤ 8*((u+v+w)+(v+w)+w)^4 - 27*mass (u+v+w) (v+w) w p q r := by
  cases p <;> cases q <;> cases r
  · have cert : 0 ≤ 8*u*u*u*u + 64*u*u*u*v + 96*u*u*u*w + 192*u*u*v*v + 576*u*u*v*w + 432*u*u*w*w + 256*u*v*v*v + 1152*u*v*v*w + 1728*u*v*w*w + 864*u*w*w*w + 128*v*v*v*v + 768*v*v*v*w + 1728*v*v*w*w + 1728*v*w*w*w + 648*w*w*w*w := by
      repeat' first | assumption | apply plus | apply OrderedRing.mul_nonneg | grind
    simp [mass]
    grind
  · have cert : 0 ≤ 8*u*u*u*u + 64*u*u*u*v + 96*u*u*u*w + 192*u*u*v*v + 576*u*u*v*w + 324*u*u*w*w + 256*u*v*v*v + 1152*u*v*v*w + 1296*u*v*w*w + 432*u*w*w*w + 128*v*v*v*v + 768*v*v*v*w + 1296*v*v*w*w + 864*v*w*w*w + 216*w*w*w*w := by
      repeat' first | assumption | apply plus | apply OrderedRing.mul_nonneg | grind
    simp [mass]
    grind
  · have cert : 0 ≤ 8*u*u*u*u + 64*u*u*u*v + 96*u*u*u*w + 192*u*u*v*v + 360*u*u*v*w + 216*u*u*w*w + 256*u*v*v*v + 504*u*v*v*w + 216*u*v*w*w + 128*v*v*v*v + 336*v*v*v*w + 216*v*v*w*w := by
      repeat' first | assumption | apply plus | apply OrderedRing.mul_nonneg | grind
    simp [mass]
    grind
  · have cert : 0 ≤ 8*u*u*u*u + 64*u*u*u*v + 96*u*u*u*w + 192*u*u*v*v + 360*u*u*v*w + 108*u*u*w*w + 256*u*v*v*v + 504*u*v*v*w + 216*u*v*w*w + 128*v*v*v*v + 336*v*v*v*w + 216*v*v*w*w := by
      repeat' first | assumption | apply plus | apply OrderedRing.mul_nonneg | grind
    simp [mass]
    grind
  · have cert : 0 ≤ 8*u*u*u*u + 64*u*u*u*v + 96*u*u*u*w + 84*u*u*v*v + 360*u*u*v*w + 324*u*u*w*w + 40*u*v*v*v + 288*u*v*v*w + 648*u*v*w*w + 432*u*w*w*w + 20*v*v*v*v + 120*v*v*v*w + 324*v*v*w*w + 432*v*w*w*w + 216*w*w*w*w := by
      repeat' first | assumption | apply plus | apply OrderedRing.mul_nonneg | grind
    simp [mass]
    grind
  · have cert : 0 ≤ 8*u*u*u*u + 64*u*u*u*v + 96*u*u*u*w + 84*u*u*v*v + 360*u*u*v*w + 216*u*u*w*w + 40*u*v*v*v + 288*u*v*v*w + 216*u*v*w*w + 20*v*v*v*v + 120*v*v*v*w + 108*v*v*w*w := by
      repeat' first | assumption | apply plus | apply OrderedRing.mul_nonneg | grind
    simp [mass]
    grind
  · have cert : 0 ≤ 8*u*u*u*u + 64*u*u*u*v + 96*u*u*u*w + 84*u*u*v*v + 144*u*u*v*w + 108*u*u*w*w + 40*u*v*v*v + 72*u*v*v*w + 20*v*v*v*v + 120*v*v*v*w + 108*v*v*w*w := by
      repeat' first | assumption | apply plus | apply OrderedRing.mul_nonneg | grind
    simp [mass]
    grind
  · have cert : 0 ≤ 8*u*u*u*u + 64*u*u*u*v + 96*u*u*u*w + 84*u*u*v*v + 144*u*u*v*w + 40*u*v*v*v + 72*u*v*v*w + 20*v*v*v*v + 120*v*v*v*w + 324*v*v*w*w + 432*v*w*w*w + 216*w*w*w*w := by
      repeat' first | assumption | apply plus | apply OrderedRing.mul_nonneg | grind
    simp [mass]
    grind
end Cycle

namespace Cycle
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
-- Upper triangle 00,01,02,11,12,22 of an arbitrary symmetric bit table.
structure Table where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool

-- Opposite pairs 01/01, 01/02, 01/12, 02/02, 02/12, 12/12.
-- Equal labels on either opposite pair cancel. Four orientations per pair of pairs.
def cycleMass (a b c : R) (F : Table) :=
  let x := a*b
  let y := a*c
  let z := b*c
  4 * ((if F.a ^^ F.b ^^ F.b ^^ F.d then x*x else 0) +
       (if F.a ^^ F.c ^^ F.b ^^ F.e then 2*x*y else 0) +
       (if F.b ^^ F.c ^^ F.d ^^ F.e then 2*x*z else 0) +
       (if F.a ^^ F.c ^^ F.c ^^ F.f then y*y else 0) +
       (if F.b ^^ F.c ^^ F.e ^^ F.f then 2*y*z else 0) +
       (if F.d ^^ F.e ^^ F.e ^^ F.f then z*z else 0))

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem reduceTable (a b c : R) (F : Table) :
    cycleMass a b c F = mass a b c (F.a ^^ F.d)
      (F.a ^^ F.c ^^ F.b ^^ F.e) (F.a ^^ F.f) := by
  rcases F with ⟨i,j,k,l,m,n⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> cases n <;> rfl

theorem upper (a b c : R) (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c)
    (F : Table) : 27 * cycleMass a b c F ≤ 8*(a+b+c)^4 := by
  rw [reduceTable]
  have h := ceiling (a-b) (b-c) c (by grind) (by grind) hc
    (F.a ^^ F.d) (F.a ^^ F.c ^^ F.b ^^ F.e) (F.a ^^ F.f)
  rw [show a-b+(b-c)+c = a by grind, show b-c+c = b by grind] at h
  grind

def entry (F : Table) (i j : Nat) : Bool :=
  match i,j with
  | 0,0 => F.a
  | 0,1 | 1,0 => F.b
  | 0,_ | _,0 => F.c
  | 1,1 => F.d
  | 1,_ | _,1 => F.e
  | _,_ => F.f
def draw (a b c : R) (h : Nat → R) := a*h 0 + b*h 1 + c*h 2
def raw (a b c : R) (F : Table) :=
  draw a b c fun i => draw a b c fun j =>
  draw a b c fun k => draw a b c fun l =>
  if entry F i k ^^ entry F i l ^^ entry F j k ^^ entry F j l then 1 else 0
set_option maxHeartbeats 0
set_option maxRecDepth 10000
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem expand81 (a b c : R) (F : Table) : raw a b c F = cycleMass a b c F := by
  rcases F with ⟨i,j,k,l,m,n⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> cases n <;>
    simp [raw, draw, entry, cycleMass] <;> grind
theorem upper81 (a b c : R) (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c)
    (F : Table) : 27 * raw a b c F ≤ 8*(a+b+c)^4 := by
  rw [expand81]
  exact upper a b c hab hbc hc F
#print axioms upper81
theorem attained : cycleMass (1:Int) 1 1 ⟨true,false,false,false,true,false⟩ = 24 := by decide
#print axioms upper
#print axioms attained
theorem sharp : 27 * raw (1:Int) 1 1 ⟨true,false,false,false,true,false⟩ =
    8 * (1+1+1)^4 := by
  rw [expand81, attained]
  decide
#print axioms sharp
end Cycle

namespace Cycle
open Lean.Grind
set_option maxHeartbeats 0
set_option maxRecDepth 10000
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
def deficit (a b c : R) : R := 4*((a-b)^4+(a-c)^4+(b-c)^4)
-- Nonnegative coefficient certificates after u=a-b, v=b-c, w=c.
theorem gapCertificate (u v w : R) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (p q r : Bool) :
    4*(u^4+(u+v)^4+v^4) ≤ 8*((u+v+w)+(v+w)+w)^4 - 27*mass (u+v+w) (v+w) w p q r := by
  cases p <;> cases q <;> cases r
  · have cert : 0 ≤ 48*u*u*u*v + 96*u*u*u*w + 168*u*u*v*v + 576*u*u*v*w + 432*u*u*w*w + 240*u*v*v*v + 1152*u*v*v*w + 1728*u*v*w*w + 864*u*w*w*w + 120*v*v*v*v + 768*v*v*v*w + 1728*v*v*w*w + 1728*v*w*w*w + 648*w*w*w*w := by
      repeat' first | assumption | apply plus | apply OrderedRing.mul_nonneg | grind
    simp [mass]
    grind
  · have cert : 0 ≤ 48*u*u*u*v + 96*u*u*u*w + 168*u*u*v*v + 576*u*u*v*w + 324*u*u*w*w + 240*u*v*v*v + 1152*u*v*v*w + 1296*u*v*w*w + 432*u*w*w*w + 120*v*v*v*v + 768*v*v*v*w + 1296*v*v*w*w + 864*v*w*w*w + 216*w*w*w*w := by
      repeat' first | assumption | apply plus | apply OrderedRing.mul_nonneg | grind
    simp [mass]
    grind
  · have cert : 0 ≤ 48*u*u*u*v + 96*u*u*u*w + 168*u*u*v*v + 360*u*u*v*w + 216*u*u*w*w + 240*u*v*v*v + 504*u*v*v*w + 216*u*v*w*w + 120*v*v*v*v + 336*v*v*v*w + 216*v*v*w*w := by
      repeat' first | assumption | apply plus | apply OrderedRing.mul_nonneg | grind
    simp [mass]
    grind
  · have cert : 0 ≤ 48*u*u*u*v + 96*u*u*u*w + 168*u*u*v*v + 360*u*u*v*w + 108*u*u*w*w + 240*u*v*v*v + 504*u*v*v*w + 216*u*v*w*w + 120*v*v*v*v + 336*v*v*v*w + 216*v*v*w*w := by
      repeat' first | assumption | apply plus | apply OrderedRing.mul_nonneg | grind
    simp [mass]
    grind
  · have cert : 0 ≤ 48*u*u*u*v + 96*u*u*u*w + 60*u*u*v*v + 360*u*u*v*w + 324*u*u*w*w + 24*u*v*v*v + 288*u*v*v*w + 648*u*v*w*w + 432*u*w*w*w + 12*v*v*v*v + 120*v*v*v*w + 324*v*v*w*w + 432*v*w*w*w + 216*w*w*w*w := by
      repeat' first | assumption | apply plus | apply OrderedRing.mul_nonneg | grind
    simp [mass]
    grind
  · have cert : 0 ≤ 48*u*u*u*v + 96*u*u*u*w + 60*u*u*v*v + 360*u*u*v*w + 216*u*u*w*w + 24*u*v*v*v + 288*u*v*v*w + 216*u*v*w*w + 12*v*v*v*v + 120*v*v*v*w + 108*v*v*w*w := by
      repeat' first | assumption | apply plus | apply OrderedRing.mul_nonneg | grind
    simp [mass]
    grind
  · have cert : 0 ≤ 48*u*u*u*v + 96*u*u*u*w + 60*u*u*v*v + 144*u*u*v*w + 108*u*u*w*w + 24*u*v*v*v + 72*u*v*v*w + 12*v*v*v*v + 120*v*v*v*w + 108*v*v*w*w := by
      repeat' first | assumption | apply plus | apply OrderedRing.mul_nonneg | grind
    simp [mass]
    grind
  · have cert : 0 ≤ 48*u*u*u*v + 96*u*u*u*w + 60*u*u*v*v + 144*u*u*v*w + 24*u*v*v*v + 72*u*v*v*w + 12*v*v*v*v + 120*v*v*v*w + 324*v*v*w*w + 432*v*w*w*w + 216*w*w*w*w := by
      repeat' first | assumption | apply plus | apply OrderedRing.mul_nonneg | grind
    simp [mass]
    grind
theorem sortedGap (a b c : R) (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c)
    (F : Table) : 27 * cycleMass a b c F + deficit a b c ≤ 8*(a+b+c)^4 := by
  rw [reduceTable]
  have h := gapCertificate (a-b) (b-c) c (by grind) (by grind) hc
    (F.a ^^ F.d) (F.a ^^ F.c ^^ F.b ^^ F.e) (F.a ^^ F.f)
  rw [show a-b+(b-c)+c = a by grind, show b-c+c = b by grind] at h
  unfold deficit
  grind

def good (a b c : R) := ∀ F, 27 * cycleMass a b c F + deficit a b c ≤ 8*(a+b+c)^4
theorem swap01 (a b c : R) (h : good b a c) : good a b c := by
  intro F
  have hh := h ⟨F.d,F.b,F.e,F.a,F.c,F.f⟩
  have eq : cycleMass b a c ⟨F.d,F.b,F.e,F.a,F.c,F.f⟩ = cycleMass a b c F := by
    simp only [cycleMass, Bool.xor_left_comm, Bool.xor_comm]
    grind
  rw [eq] at hh
  unfold deficit at *
  grind
theorem swap12 (a b c : R) (h : good a c b) : good a b c := by
  intro F
  have hh := h ⟨F.a,F.c,F.b,F.f,F.e,F.d⟩
  have eq : cycleMass a c b ⟨F.a,F.c,F.b,F.f,F.e,F.d⟩ = cycleMass a b c F := by
    simp only [cycleMass, Bool.xor_left_comm, Bool.xor_comm]
    grind
  rw [eq] at hh
  unfold deficit at *
  grind
theorem allGap (a b c : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (F : Table) :
    27 * raw a b c F + deficit a b c ≤ 8*(a+b+c)^4 := by
  rw [expand81]
  suffices g : good a b c from g F
  have go (x y z : R) (h : y ≤ x) (h1 : 0 ≤ y) (h2 : 0 ≤ z) : good x y z := by
    by_cases hz : z ≤ y
    · exact sortedGap x y z h hz h2
    apply swap12
    by_cases hx : z ≤ x
    · exact sortedGap x z y hx (by grind) h1
    exact swap01 _ _ _ (sortedGap z x y (by grind) h h1)
  by_cases hab : b ≤ a
  · exact go a b c hab hb hc
  exact swap01 _ _ _ (go b a c (by grind) ha hc)
#print axioms allGap
end Cycle

namespace Saddle
open Eight Cycle Lean.Grind
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
attribute [local instance] Semiring.natCast
variable {R : Type} [CommRing R] {n : Nat}
def canonical : Table := ⟨true,false,false,false,true,false⟩
def cell (F : Table) (i j : C) := entry F i.val j.val
theorem rule : ∀ i j : C, cell canonical i j = bit i j 0 := by decide
def foldBit {A : Type} (xs : List A) (f : A → Bool) :=
  xs.foldr (fun i b => b ^^ f i) false
def signal (G : Graph (Fin n)) (F : Table) (f : Fin n → C) (x y : C) : Bool :=
  cell F x y ^^ foldBit G.left (fun i => cell F x (f i)) ^^
    foldBit G.right (fun i => cell F y (f i)) ^^
    foldBit G.rest (fun e => cell F (f e.1) (f e.2))
theorem same (G : Graph (Fin n)) (f : Fin n → C) (x y : C) :
    (signal G canonical f x y).toNat = hit G f x y := by
  simp only [signal,rule]
  rfl
def pick (a b c : R) (h : C → R) := a*h 0+b*h 1+c*h 2
def sample (a b c : R) : (n : Nat) → ((Fin n → C) → R) → R
  | 0, h => h Fin.elim0
  | k+1, h => pick a b c fun x => sample a b c k fun f => h (push x f)
-- Independent draws on all vertices. Weights sum to one in probability statements.
def prob (G : Graph (Fin n)) (F : Table) (a b c : R) : R :=
  sample a b c n fun f => pick a b c fun x => pick a b c fun y =>
    if signal G F f x y then 1 else 0
theorem pickUniform (q t : R) (g : C → Nat) :
    pick q q q (fun i => t * (NatCast.natCast (g i) : R)) = q*t*(NatCast.natCast (sum3 g) : R) := by
  simp only [pick,sum3,Semiring.natCast_add]
  grind
theorem sampleUniform (q : R) (h : (Fin n → C) → Nat) :
    sample q q q n (fun f => q^2 * (NatCast.natCast (h f) : R)) = q^(n+2) * (NatCast.natCast (total n h) : R) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sample,total]
    have e (x : C) := ih (fun f => h (push x f))
    simp only [e]
    rw [pickUniform q _ (fun x => total k (fun f => h (push x f)))]
    rw [show k+1+2 = k+2+1 by omega, Semiring.pow_succ q (k+2)]
    grind
theorem uniform (G : Graph (Fin n)) (q : R) :
    prob G canonical q q q = q^(n+2) * (NatCast.natCast (total n (hits G)) : R) := by
  have e (f : Fin n → C) (x y : C) :
      (if signal G canonical f x y then (1:R) else 0) = (1:R) * (NatCast.natCast (hit G f x y) : R) := by
    rw [← same]
    cases signal G canonical f x y <;> simp [Bool.toNat, Semiring.natCast_one, Semiring.natCast_zero] <;> grind
  have g (f : Fin n → C) (x : C) :
      pick q q q (fun y => if signal G canonical f x y then (1:R) else 0) =
        q * (NatCast.natCast (sum3 (hit G f x)) : R) := by
    simp only [e]
    rw [pickUniform q 1 (hit G f x)]
    grind
  unfold prob
  simp only [g]
  have z (f : Fin n → C) :
      pick q q q (fun x => q * (NatCast.natCast (sum3 (hit G f x)) : R)) = q^2 * (NatCast.natCast (hits G f) : R) := by
    rw [pickUniform q q (fun x => sum3 (hit G f x))]
    unfold hits
    grind
  simp only [z]
  exact sampleUniform q (hits G)

theorem constant (a b c : R) (s : a+b+c=1) (n : Nat) (k : R) :
    sample a b c n (fun _ => k) = k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sample,ih,pick]
    grind

-- The cycle is x-y-1-0-x. Indices from 2 onwards are isolated.
def four (m : Nat) : Graph (Fin (m+2)) :=
  ⟨[0],[1],[(1,0)]⟩
theorem exchange (a b c : R) (h : C → C → R) :
    pick a b c (fun x => pick a b c (h x)) = pick a b c (fun y => pick a b c (fun x => h x y)) := by
  unfold pick
  grind
theorem square (m : Nat) (F : Table) (a b c : R) (s : a+b+c=1) :
    prob (four m) F a b c = raw a b c F := by
  have e (u v : C) (f : Fin m → C) (x y : C) :
      signal (four m) F (push u (push v f)) x y =
      (cell F v u ^^ cell F v y ^^ cell F x u ^^ cell F x y) := by
    change (cell F x y ^^ (false ^^ cell F x u) ^^ (false ^^ cell F y v) ^^
      (false ^^ cell F v u)) = _
    have sym : ∀ i j : C, cell F i j = cell F j i := by
      rcases F with ⟨i,j,k,l,p,r⟩
      cases i <;> cases j <;> cases k <;> cases l <;> cases p <;> cases r <;> decide
    rw [sym y v]
    simp [Bool.xor_comm]
  unfold prob
  simp only [sample]
  simp only [e,constant a b c s]
  let z := fun u v x y : C => if cell F v u ^^ cell F v y ^^ cell F x u ^^ cell F x y then (1:R) else 0
  rw [exchange a b c (fun u v => pick a b c fun x => pick a b c (z u v x))]
  have sw (v : C) := exchange a b c (fun u x => pick a b c (z u v x))
  change pick a b c (fun v => pick a b c (fun u => pick a b c (fun x => pick a b c (z u v x)))) = _
  simp only [sw]
  rfl
end Saddle

namespace Saddle
open Eight Cycle Lean.Grind
attribute [local instance] Semiring.natCast
set_option maxHeartbeats 3000000
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {n : Nat}
theorem floorProb (G : Graph (Fin n)) (q : R) (hq : 3*q=1) :
    8 ≤ 27 * prob G canonical q q q := by
  rw [uniform]
  have h := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ (lower G)
  simp only [Semiring.natCast_mul, Semiring.natCast_pow, ← Semiring.ofNat_eq_natCast 8, ← Semiring.ofNat_eq_natCast 3, ← Semiring.ofNat_eq_natCast 27] at h
  have aux (k : Nat) : 0 ≤ q^k ∧ q^k * 3^k = 1 := by
    induction k with
    | zero => simp only [Semiring.pow_zero]; grind
    | succ k ih =>
      rw [Semiring.pow_succ q k, Semiring.pow_succ (3:R) k]
      constructor
      · exact OrderedRing.mul_nonneg ih.1 (by grind)
      · rw [show q^k*q*(3^k*3) = (q^k*3^k)*(3*q) by grind, hq, ih.2]
        grind
  have key := OrderedRing.mul_le_mul_of_nonneg_left h (aux (n+2)).1
  have eq := (aux (n+2)).2
  grind

theorem fourth (x : R) : 0 ≤ x^4 := by
  rw [show x^4 = (x^2)^2 by grind]
  exact OrderedRing.sq_nonneg
theorem fourthPos (x : R) (h : x ≠ 0) : 0 < x^4 := by
  have h2 : 0 < x*x := by
    by_cases h1 : 0 < x
    · exact OrderedRing.mul_pos h1 h1
    exact OrderedRing.mul_pos_of_neg_of_neg (by grind) (by grind)
  rw [show x^4 = (x*x)*(x*x) by grind]
  exact OrderedRing.mul_pos h2 h2
theorem nonneg (a b c : R) : 0 ≤ deficit a b c := by
  have := fourth (a-b)
  have := fourth (a-c)
  have := fourth (b-c)
  unfold deficit
  grind
theorem stability (m : Nat) (F : Table) (a b c : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1) :
    27 * prob (four m) F a b c + deficit a b c ≤ 8 := by
  rw [square m F a b c hs]
  have h := allGap a b c ha hb hc F
  rw [hs] at h
  grind

theorem rigidity (m : Nat) (F : Table) (a b c : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1)
    (win : 8 ≤ 27 * prob (four m) F a b c) :
    3*a = 1 ∧ a=b ∧ b=c := by
  have h := stability m F a b c ha hb hc hs
  unfold deficit at h
  have := fourth (a-b)
  have := fourth (a-c)
  have := fourth (b-c)
  have ab : a=b := by
    apply Classical.byContradiction
    intro hab
    have := fourthPos (a-b) (by grind)
    grind
  have bc : b=c := by
    apply Classical.byContradiction
    intro hbc
    have := fourthPos (b-c) (by grind)
    grind
  grind

theorem minimax (m : Nat) (q : R) (hq : 3*q=1) :
    (∀ G : Graph (Fin (m+2)), 8 ≤ 27 * prob G canonical q q q) ∧
    (∀ (F : Table) (a b c : R), 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c=1 →
        27 * prob (four m) F a b c ≤ 8) ∧
    27 * prob (four m) canonical q q q = 8 := by
  have ceiling (F : Table) (a b c : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (hs : a+b+c=1) : 27 * prob (four m) F a b c ≤ 8 := by
    have := stability m F a b c ha hb hc hs
    have := nonneg a b c
    grind
  refine ⟨fun G => floorProb G q hq, ceiling, ?_⟩
  have h : 0 ≤ q := by grind
  have := ceiling canonical q q q h h h (by grind)
  have := floorProb (four m) q hq
  grind

theorem bestConstant (k : R)
    (h : ∀ (F : Table) (a b c : R), 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c=1 →
      27 * raw a b c F + k*((a-b)^4+(a-c)^4+(b-c)^4) ≤ 8) : k ≤ 4 := by
  have H := h canonical 1 0 0 (by grind) (by grind) (by grind) (by grind)
  rw [expand81] at H
  simp [cycleMass,canonical] at H
  grind
-- A concrete instance with q = 1/3, using only the standard library.
theorem rational (m : Nat) :
    27 * prob (four m) canonical (1/3 : Rat) (1/3) (1/3) = 8 :=
  (minimax m (1/3 : Rat) (by grind)).2.2
#print axioms rational
#print axioms minimax
#print axioms stability
#print axioms rigidity
#print axioms bestConstant
end Saddle
