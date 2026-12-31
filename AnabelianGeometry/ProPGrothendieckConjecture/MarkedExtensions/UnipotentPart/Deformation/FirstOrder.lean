import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Deformation.ClassLifting

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Submodule PowerSeries
variable {O R S K J I : Type} [Group O] [TopologicalSpace O] [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [Fintype J] [Fintype I]
def s5D (ω : S →+* R⟦X⟧) (η : O →* S) (θ : O →* R) (μ : O → R) (z : J → O) : Prop := (∀ n, Continuous fun f => coeff n (ω f)) ∧ Continuous η ∧
  (∀ x, constantCoeff (ω (η x)) = θ x ∧ coeff 1 (ω (η x)) = μ x * θ x) ∧ ∃ d, cocyclesGivenByRelationValues η z d ∧ cocyclesGivenByRelationValues θ z (fun i => constantCoeff (ω (d i))) ∧ ∃ k, constantCoeff (ω (d k)) ≠ 0
variable {ω : S →+* R⟦X⟧} {η : O →* S} {θ : O →* R} {μ : O → R} {z : J → O} (H : s5D ω η θ μ z)
include H
omit [IsTopologicalRing S]
end ProPGrothendieck.MarkedExtensions₂.B
