import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.Part03
import AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.ZeroSetInvariance
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorBasis.NormalizedData
import AnabelianGeometry.Foundations.Curves.RegularDifferentials.ValueAtPlace
import AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.HomSums

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section W

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem place_push_push {C : Cv k Ω} (a b : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) :
    B.HPlace.push (ka a) (B.HPlace.push (ka b) V) = B.HPlace.push (ka (a * b)) V := by
  apply Subtype.ext
  ext x
  have e : (a * b).symm x = b.symm (a.symm x) := by
    apply (a * b).injective; simp [AlgEquiv.mul_apply]
  simp [B.HPlace.push, ka, ValuationSubring.mem_comap, e]

end W

end PadicSections.G.Mv
