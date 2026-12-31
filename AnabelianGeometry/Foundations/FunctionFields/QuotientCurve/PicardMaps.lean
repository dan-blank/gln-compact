import Mathlib
import AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.NormIdentity
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TateModule

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotC

open PadicSections.B PadicSections.H.YFixQuotA PadicSections.H.YFixQuotA5 PadicSections.H.YFixQuotA6 PadicSections.H.YFixQuotB

variable {K FY F' : Type} [Field K] [Field FY] [Field F'] [Algebra K FY] [Algebra K F']
  [Algebra F' FY] [IsScalarTower K F' FY]

structure Hyp (σ : ConstantPreservingAut₃ K FY) (h : ℕ) : Prop where
  hint : ∀ x : FY, IsIntegral F' x
  hU' : ∀ P : HPlace K F', ∃ t : F', IsUnif P t
  hD : ∀ f : FY, f ≠ 0 → ∃ D : HDiv K FY, IsDivOf K FY f D
  hU : ∀ V : HPlace K FY, ∃ t : FY, IsUnif V t
  hD' : ∀ f : F', f ≠ 0 → ∃ D : HDiv K F', IsDivOf K F' f D
  hσh : σ.σ ^ h = 1
  hfix : ∀ f : FY, f ∈ Set.range (algebraMap F' FY) ↔ σ.σ f = f
  hDP : ∀ D ∈ Prin K FY, HDiv.deg D = 0
  hdiv : ∀ N : ℕ, 1 ≤ N → ∀ x : PicardZero K F', ∃ y : PicardZero K F', N • y = x
  hD1 : ∀ V : HPlace K FY, V.deg = 1
  hD1' : ∀ P : HPlace K F', P.deg = 1

variable {σ : ConstantPreservingAut₃ K FY} {h : ℕ} (H : Hyp (F' := F') σ h)

end YFixQuotC
end H
end PadicSections
