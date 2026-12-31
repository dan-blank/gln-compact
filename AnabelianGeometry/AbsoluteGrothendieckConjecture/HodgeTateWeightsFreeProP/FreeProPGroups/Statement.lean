import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def freeBasisHoms : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (V : Subgroup F) (d : ℕ) (g : Fin d → V),
    IsOpen (V : Set F) → IsFreeProPBasis p V d g →
    (∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
      [T2Space P] [TotallyDisconnectedSpace P],
      (∀ N : Subgroup P, IsOpen (N : Set P) → N.Normal → ∃ k : ℕ, N.index = p ^ k) →
      ∀ a : Fin d → P, ∃! f : V →* P, Continuous f ∧ ∀ i, f (g i) = a i) ∧
    (∀ c : Fin d → ℤ_[p], ∃! f : V → ℤ_[p], IsContinuousPadicAddHom p f ∧ ∀ i, f (g i) = c i) ∧
    ∀ ψ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ → ∀ c : Fin d → ℂ_[p],
      ∃! φ : V → ℂ_[p], φ ∈ crossedHomSubmodule p V ψ ∧ ∀ i, φ (g i) = c i

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
