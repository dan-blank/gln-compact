import AutomorphicForms.GeneralLinear.BridgeTransfers.Statement
import Mathlib.Data.Fin.SuccPred

open Filter Topology

noncomputable section
namespace GeneralLinearForms.QuarticTwistFamilies
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison

class Fn (C : Type) where
  i : C
  (inv exp log re im nrm : C → C)
open Fn
structure FiniteList (C : Type) where
  n : Nat
  z : Fin n → C
def Inj {X Y : Type} (f : X → Y) : Prop := ∀ x y, f x = f y → x = y
def ForAllButFinitelyMany {P : Type} (p : P → Prop) : Prop := ∃ (l : Nat) (s : Fin l → P), ∀ v, (∀ i, v ≠ s i) → p v
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ a b, a * b = p → a = 1 ∨ b = 1
section
variable {C E Ω : Type} [Ops C] [Ops E] [Ops Ω]
def FiniteList.map (f : C → C) (a : FiniteList C) : FiniteList C := ⟨a.n, fun i => f (a.z i)⟩
def FiniteList.ch (a : FiniteList C) (X : C) : C := prod fun i => X + -a.z i
def det : ∀ n, Mat n C → C := Nat.rec (fun _ => 1) fun n d g =>
  sum (List.ofFn fun j : Fin (n + 1) => pow (-1) j.val * g ⟨0, Nat.succ_pos n⟩ j * d fun a b => g a.succ (j.succAbove b))
variable (κ : E → Ω)
end

variable {C : Type} [Ops C] [TopologicalSpace C] [Fn C]
def le (x y : C) : Prop := Nonneg (y + -x)
def lt (x y : C) : Prop := Pos (y + -x)
def cj (x : C) : C := re x + -(i * im x)
def pw (t s : C) : C := exp (log t * s)
def Der (f : C → C) (d s : C) : Prop := Tendsto (fun h => inv h * (f (s + h) + -f s)) (𝓝[{h | h ≠ 0}] 0) (𝓝 d)
def Entire (f : C → C) : Prop := ∀ s, ∃ d, Der f d s
structure IsFn (c : Fin 2 → C) : Prop extends IsComplex c where
  i : i = c 1
  inv : inv (0 : C) = 0 ∧ ∀ x : C, x ≠ 0 → x * inv x = 1
  re : ∀ x : C, Nonneg (re x * re x) ∧ Nonneg (im x * im x) ∧ x = re x + Fn.i * im x
  nrm : ∀ x : C, Nonneg (nrm x) ∧ nrm x * nrm x = x * cj x
  exp : exp (0 : C) = 1 ∧ ∀ s : C, Der exp (exp s) s
  log : ∀ t : C, Pos t → im (log t) = 0 ∧ Fn.exp (log t) = t
variable {P : Type} (q : P → Nat) (V : P → Prop)
def Eul (F : P → C → C) (s x : C) : Prop := ∀ U ∈ 𝓝 x, ∃ (l : Nat) (u : Fin l → P), ∀ (r : Nat) (w : Fin r → P), Inj w → (∀ i, ¬ V (w i)) →
  (∀ j, V (u j) ∨ ∃ i, w i = u j) → (prod fun i => inv (F (w i) (pw (nat (q (w i))) (-s)))) ∈ U
variable {E T Ω : Type} [Ops E] [Ops T] [Ops Ω] [TopologicalSpace T] (κ : E → Ω)
end GeneralLinearForms.QuarticTwistFamilies
