import Mathlib
import AnabelianGeometry.Foundations.Curves.DoubleCovers.GaloisInvolution
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Degree02
import AnabelianGeometry.Foundations.Valuations.ExtensionsOfValuationRings.ConjugacyAndApproximation
import AnabelianGeometry.Foundations.Families.ArtinSchreier.GenericCurveStatement

noncomputable section

namespace PadicSections
namespace G
namespace QuadraticCoverFibre

open PadicSections.B

variable {k C Y : Type} [Field k] [Field C] [Field Y] [Algebra k C] [Algebra k Y]
  [Algebra C Y] [IsScalarTower k C Y]

abbrev doubleCoverInclusion : C →ₐ[k] Y := IsScalarTower.toAlgHom k C Y

def tK (τ : Y ≃ₐ[C] Y) : ConstantPreservingAut₃ k Y := ConstAutOfAlgEquiv (τ.restrictScalars k)

variable [IsAlgClosed k] (hC : IsFunField k C) (hY : IsFunField k Y)

theorem res_push (τ : Y ≃ₐ[C] Y) (W : HPlace k Y) :
    VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion (HPlace.push (tK τ) W) = VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W := by
  apply Subtype.ext
  ext x
  change τ.symm (algebraMap C Y x) ∈ W.1 ↔ algebraMap C Y x ∈ W.1
  rw [AlgEquiv.commutes]

theorem res_over (W : HPlace k Y) :
    W.1.comap (algebraMap C Y) = (VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W).1 := rfl

theorem fib (h2 : Module.finrank C Y = 2) (τ : Y ≃ₐ[C] Y) (hτ : τ ≠ 1) (W W' : HPlace k Y)
    (h : VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W' = VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W) :
    W' = W ∨ W' = HPlace.push (tK τ) W := by
  have := QuadraticCoverGalois.fd h2
  have := QuadraticCoverGalois.galois h2 τ hτ
  obtain ⟨σ, hσ⟩ := PlaceCenterApproximation.trans (VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W).1 W.1 W'.1 (res_over hC hY W)
    ((res_over hC hY W').trans (congrArg Subtype.val h))
  rcases QuadraticCoverGalois.eq_or h2 τ hτ σ with rfl | rfl
  · left; apply Subtype.ext; rw [hσ]; ext x; rfl
  · right; apply Subtype.ext; rw [hσ]; rfl

end QuadraticCoverFibre
end G
end PadicSections
