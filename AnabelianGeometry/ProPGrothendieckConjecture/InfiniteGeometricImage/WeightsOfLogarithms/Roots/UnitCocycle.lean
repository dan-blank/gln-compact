import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.FlagStep

noncomputable section
namespace ProPGrothendieck.SO.F
open Module MulAction Matrix
open scoped Pointwise
variable {Λ F V Γ J : Type} [CommRing Λ] [IsDomain Λ]
variable [TopologicalSpace Λ] [IsTopologicalRing Λ] [CompactSpace Λ] [T2Space Λ]
variable [Field F] [Algebra Λ F] [IsFractionRing Λ F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MulSemiringAction Γ Λ] [ContinuousSMul Γ Λ]
  [MulSemiringAction Γ F] [DistribMulAction Γ V] [SMulDistribClass Γ F V] [TopologicalSpace J] [MulAction Γ J] [ContinuousSMul Γ J] (ev : J → Dual F V)
variable (Λ Γ) in
structure trC : Prop where
  al : ∀ (g : Γ) (a : Λ), algebraMap Λ F (g • a) = g • algebraMap Λ F a
  inj : ∀ v ≠ 0, ∃ y, ev y v ≠ 0
  eq : ∀ (g : Γ) v y, ev y (g • v) = g • ev (g⁻¹ • y) v
  int : ∀ v, ∃ b ≠ 0, ∃ c : J → Λ, Continuous c ∧ ∀ y, algebraMap Λ F (c y) = ev y (algebraMap Λ F b • v)
variable {ev} (H : trC Λ Γ ev)
include H
end ProPGrothendieck.SO.F
