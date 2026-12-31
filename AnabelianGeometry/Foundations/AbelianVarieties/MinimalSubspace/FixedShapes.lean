import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.SpanIntersection
import AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.Saturation
import AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.FiniteFamilies
import AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.InterpolationCoefficients

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaFormShape

theorem ys {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω}
    (S : Sf T C₁ C₂) (x : S.X) : ∃ y₁ y₂ : T.M, ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ ∧ ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ ∧
      y₁ + y₂ = S.m • S.rep x := by
  obtain ⟨y₁, hy₁⟩ := QuotientAddGroup.mk_surjective (S.π₁ S.P₁)
  refine ⟨y₁, S.m • S.rep x - y₁, hy₁, ?_, by abel⟩
  have hx : ZarhinThetaJacobians.cl T (S.rep x) = x.1 := Quotient.out_eq x.1
  have h2 := x.2
  change (QuotientAddGroup.mk (S.m • S.rep x - y₁) : ZarhinThetaJacobians.ThetaQuotientGroup T) = _
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul]
  change S.m • ZarhinThetaJacobians.cl T (S.rep x) - ZarhinThetaJacobians.cl T y₁ = _
  rw [hx, show ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ from hy₁, h2]
  abel

end ThetaFormShape

end PadicSections.G.Mv
