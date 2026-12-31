import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OuterActionOfCurve

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
section
variable (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] {K Ω : Type} [NormedField K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω}
  (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) {R : Subalgebra K Ω} (m : Ideal (integralClosure R Ω))
def StabilisesPoint (s : Ω → Ω) : Prop := ∀ y z : integralClosure R Ω, z.1 = s y → (z ∈ m ↔ y ∈ m)
end
end ProPGrothendieck.SurfaceActionLimitTower
