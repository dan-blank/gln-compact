import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ]

open Classical in
def cosetIndicator₂ (V : Subgroup Φ) (y q : Φ) : ℤ_[p] := if (q : Φ ⧸ V) = (y : Φ ⧸ V) then 1 else 0

def isCompatibleEquivariantFamily (R : Subgroup Φ) (V : ℕ → Subgroup Φ) (la : ℕ → Φ → Φ → ℤ_[p]) : Prop :=
  (∀ (i : ℕ) (r q : Φ), ∀ v ∈ V i, la i r (q * v) = la i r q) ∧
  (∀ i : ℕ, ∀ r ∈ R, ∀ q : Φ,
    la i r q = ∑ᶠ t : V i ⧸ (V (i + 1)).subgroupOf (V i), la (i + 1) r (q * (t.out : Φ))) ∧
  (∀ (i : ℕ) (q : Φ), ContinuousOn (fun r : Φ => la i r q) R) ∧
  (∀ i : ℕ, ∀ r ∈ R, ∀ r' ∈ R, ∀ q : Φ, la i (r * r') q = la i r q + la i r' q) ∧
  (∀ (i : ℕ) (y : Φ), ∀ r ∈ R, ∀ q : Φ, la i (y * r * y⁻¹) q = la i r (y⁻¹ * q))

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
