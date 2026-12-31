import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def OrderOneCellMassBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (j : ℕ), FT p μ 1 →
    (∃ (C : ℝ) (n₁ : ℕ), ∀ n ≥ n₁, ∀ a f, IsInd p f (cell p n a) → ‖μ f‖ ≤ C * (p : ℝ) ^ (j * n)) →
    ∀ a f, IsInd p f (cell p 1 a) → ‖μ f‖ ≤ (p : ℝ) ^ (2 * j)

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def PowerNearlyFixesHoms (φ : MulAut F) (V : Subgroup F) : Prop :=
  ∃ c : ℕ, Keeps (φ ^ p ^ c : MulAut F) V ∧ ∀ lam, IsHom p V lam → ∀ x ∈ V,
    ‖lam ((φ ^ p ^ c : MulAut F) x) - lam x‖ ≤ (p : ℝ) ^ (-2 : ℤ)
end Group

def PresentationAbelianisationHeisenberg : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F],
    (∀ V : Subgroup F, IsOpen (V : Set F) → Surf p V ∨ IsFreeProP p V) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Heis p V

end
end AbsoluteGrothendieck.ScaledProcyclicMoments
