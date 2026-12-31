import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def crossedHomRestrictionIso : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (V U : Subgroup F) (hUV : U ≤ V),
    IsOpen (V : Set F) → IsOpen (U : Set F) →
    ∀ hN : (∀ v ∈ V, ∀ u ∈ U, v * u * v⁻¹ ∈ U),
    ∀ ψ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ → (∀ u : U, ψ ⟨u, hUV u.2⟩ = 1) →
      (∀ φ ∈ crossedHomSubmodule p V ψ, (∀ u : U, φ ⟨u, hUV u.2⟩ = 0) ↔ φ ∈ coboundarySubmodule p V ψ) ∧
      ∀ f : U → ℂ_[p], isContinuousHomToCp p U f →
        (∀ (v : V) (u : U), f ⟨(v : F) * u * (v : F)⁻¹, hN v v.2 u u.2⟩ =
          (ψ v : ℂ_[p]) * f u) →
        ∃ φ ∈ crossedHomSubmodule p V ψ, ∀ u : U, φ ⟨u, hUV u.2⟩ = f u

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
