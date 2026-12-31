import AnabelianGeometry.Foundations.PadicGroups.NonscalarKernel.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Grp
variable (p : ℕ) [Fact p.Prime] {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]

def IsDivisibleByPrimePow (k : ℕ) (Y : AA) : Prop := ∃ y : AA, Y = ((p : ℤ_[p]) ^ k) • y

def IsPadicLog (g : AA) (X : AA) : Prop := ∀ m : ℕ, IsDivisibleByPrimePow p (2 * m) (g ^ (p ^ m) - 1 - ((p : ℤ_[p]) ^ m) • X)

def LL (Ga : Subgroup AAˣ) : Set AA :=
  {X | ∃ (g : ℕ → AAˣ) (c : ℕ → ℕ), (∀ m, g m ∈ Ga) ∧ Filter.Tendsto c Filter.atTop Filter.atTop ∧
    ∀ m, IsDivisibleByPrimePow p (m + c m) ((g m : AA) - 1 - ((p : ℤ_[p]) ^ m) • X)}

end Grp

end Hzk
end G
end PadicSections
