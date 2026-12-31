import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.MatrixLogarithm
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.CyclotomicFrobenius
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.ContinuousDeckTransformation
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TateModule
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree
import AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.Defs
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements

open Matrix

namespace PadicSections
namespace B

def CutGood (p : ℕ) (k : Type) [Field k] (FY : Type) [Field FY] [Algebra (AlgebraicClosure k) FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (g₀ : ℕ) : Prop :=
  ∃ (O : ValuationSubring (AlgebraicClosure k)) (Fb : Type) (_ : Field Fb)
    (_ : Algebra (IsLocalRing.ResidueField O) Fb) (G : V.GoodRed (AlgebraicClosure k) O FY Fb),
    O.valuation (p : (AlgebraicClosure k)) < 1 ∧ G.genus = g₀ ∧ G.NoDefect ∧
    ∃ U : Subgroup (AbsGaloisGroup k), IsOpen (U : Set (AbsGaloisGroup k)) ∧
      ∀ γ ∈ U, (∀ z : (AlgebraicClosure k), z ∈ O ↔ γ z ∈ O) → ∀ f : FY, f ∈ G.A ↔ (act γ).σ f ∈ G.A

def NumberFieldCoverData (p : ℕ) (k : Type) [Field k] (FYk FY : Type) [Field FYk] [Field FY] [Algebra k FYk]
    [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY] (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ) (pts : ℕ → HPlace k FYk) : Prop :=
  5 ≤ p ∧ q.Prime ∧ q ≠ p ∧ 1 ≤ m ∧ IsFunField k FYk ∧ IsFunField (AlgebraicClosure k) FY ∧
  (∃ g₀ : ℕ, 4 ≤ g₀ ∧ IsGenus k FYk (g₀ : ℤ) ∧ CutGood p k FY act g₀) ∧
  V.IsConstantFieldExtension k FYk (AlgebraicClosure k) FY ∧
  (∀ z : k, algebraMap FYk FY (algebraMap k FYk z) = algebraMap (AlgebraicClosure k) FY (algebraMap k (AlgebraicClosure k) z)) ∧
  (∀ (γ : AbsGaloisGroup k) (z : (AlgebraicClosure k)), (act γ).σ (algebraMap (AlgebraicClosure k) FY z) = algebraMap (AlgebraicClosure k) FY (γ z)) ∧
  (∀ (γ : AbsGaloisGroup k) (f : FYk), (act γ).σ (algebraMap FYk FY f) = algebraMap FYk FY f) ∧
  (∀ (γ γ' : AbsGaloisGroup k) (f : FY), (act (γ * γ')).σ f = (act γ).σ ((act γ').σ f)) ∧
  (∀ z : (AlgebraicClosure k), δ.σ (algebraMap (AlgebraicClosure k) FY z) = algebraMap (AlgebraicClosure k) FY z) ∧
  (∀ (γ : AbsGaloisGroup k) (f : FY), (act γ).σ (δ.σ f) = δ.σ ((act γ).σ f)) ∧
  δ.σ ^ (q ^ m) = 1 ∧ δ.σ ^ (q ^ (m - 1)) ≠ 1 ∧ Function.Injective pts ∧ (∀ i, (pts i).deg = 1)

def CutTate (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k] (FY : Type) [Field FY]
    [Algebra (AlgebraicClosure k) FY] (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (φ : TateMod (AlgebraicClosure k) FY p ≃+ (Fin g × Bool → ℤ_[p]))
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ) : Prop :=
  IsTateBasis p φ ∧ (∀ γ, ActsBy p φ (act γ) (ρ γ)) ∧ ActsBy p φ δ Dt ∧
  (∀ (γ : AbsGaloisGroup k) (n : ℕ) (z : AlgebraicClosure k), z ^ (p ^ n) = 1 → ∃ e : ℕ,
    ((e : ℤ_[p]) - (χ γ : ℤ_[p])) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧ γ z = z ^ e) ∧
  Continuous ρ ∧ Continuous (fun γ => (χ γ : ℤ_[p]))

end B
end PadicSections
