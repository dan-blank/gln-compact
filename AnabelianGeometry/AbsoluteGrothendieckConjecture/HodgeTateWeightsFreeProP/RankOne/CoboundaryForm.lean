import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

def crossedHomDeterminedOnGenerators (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] (x y : F) :
    Prop :=
  ∀ ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → ∀ a b : ℂ_[p],
    ∃! φ : (⊤ : Subgroup F) → ℂ_[p],
      φ ∈ crossedHomSubmodule p ⊤ ψ ∧ φ (toTopSubgroup x) = a ∧ φ (toTopSubgroup y) = b

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
