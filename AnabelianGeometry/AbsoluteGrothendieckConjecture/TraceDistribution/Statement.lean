import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statement

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def Triv (T : F → F) (N : Subgroup F) : Prop := ∀ x, x⁻¹ * T x ∈ N

def Pro (φ : MulAut F) : Prop :=
  ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∃ j : ℕ, Triv (φ ^ p ^ j : MulAut F) N

def om {V : Subgroup F} {g : ℕ} (a b : Fin g → V) (l l' : F → ℤ_[p]) : ℤ_[p] :=
  ∑ i, (l (a i) * l' (b i) - l (b i) * l' (a i))

end Group

end
end AbsoluteGrothendieck.SecondMomentModules
