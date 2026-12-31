import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Index

namespace TameKummerData

noncomputable section

def NoncommPadicPowerSeries (p : ℕ) [Fact p.Prime] (ι : Type) : Type := List ι → ℤ_[p]

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι κ : Type}

def one : NoncommPadicPowerSeries p ι := fun w => if w = [] then 1 else 0
def var [DecidableEq ι] (c : ι) : NoncommPadicPowerSeries p ι := fun w => if w = [c] then 1 else 0
def add (f g : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι := fun w => f w + g w
def neg (f : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι := fun w => - f w
def smul (a : ℤ_[p]) (f : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι := fun w => a * f w
def mul (f g : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι :=
  fun w => ∑ i ∈ Finset.range (w.length + 1), f (w.take i) * g (w.drop i)
def npow (f : NoncommPadicPowerSeries p ι) : ℕ → NoncommPadicPowerSeries p ι
  | 0 => one
  | n + 1 => mul (npow f n) f
def aug (f : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι := fun w => if w = [] then 0 else f w
def inv (f : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι :=
  fun w => ∑ n ∈ Finset.range (w.length + 1), npow (neg (aug f)) n w
def conj (b g : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι := mul (inv b) (mul g b)
def prodL : List (NoncommPadicPowerSeries p ι) → NoncommPadicPowerSeries p ι
  | [] => one
  | f :: l => mul f (prodL l)
def gen [DecidableEq ι] (c : ι) : NoncommPadicPowerSeries p ι := add one (var c)
def magnus [DecidableEq ι] (w : FreeGroup ι) : NoncommPadicPowerSeries p ι :=
  prodL (w.toWord.map fun cb => if cb.2 then gen cb.1 else inv (gen cb.1))
def F (p : ℕ) [Fact p.Prime] (ι : Type) [DecidableEq ι] : Set (NoncommPadicPowerSeries p ι) :=
  {g | ∀ N k : ℕ, ∃ w : FreeGroup ι, ∀ u : List ι, u.length ≤ N →
    (p : ℤ_[p]) ^ k ∣ g u - magnus w u}
end NoncommPadicPowerSeries

open NoncommPadicPowerSeries

structure S6Cusps where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  ord : List ι

attribute [instance] S6Cusps.fin S6Cusps.dec

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι]

def br (f g : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι := add (mul f g) (neg (mul g f))

inductive Lie : ℕ → NoncommPadicPowerSeries p ι → Prop
  | var (c : ι) : Lie 1 (var c)
  | br {j : ℕ} (c : ι) {y : NoncommPadicPowerSeries p ι} : Lie j y → Lie (j + 1) (br (var c) y)
  | zero (j : ℕ) : Lie j (fun _ => 0)
  | add {j : ℕ} {f g : NoncommPadicPowerSeries p ι} : Lie j f → Lie j g → Lie j (add f g)
  | smul {j : ℕ} (a : ℤ_[p]) {f : NoncommPadicPowerSeries p ι} : Lie j f → Lie j (smul a f)

end NoncommPadicPowerSeries

end

end TameKummerData
