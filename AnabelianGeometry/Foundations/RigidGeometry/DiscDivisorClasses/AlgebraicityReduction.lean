import Mathlib
import AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.OneUnitProducts
import AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.FunctionOfProduct
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def ProductFromFunction : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K), C.ι = (IntegerSubring₃ k').subtype → ∀ ex : F →+* K, (∀ a, C.co (ex a) = X.e a) →
        ∀ (m : DiscPoint b r →₀ ℤ) (x y : K), x ∈ C.A → y ∈ C.B → U1 x → U1 y →
          m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ n.toNat) = x * y * m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ (-n).toNat) →
          ∃ a : F, a ≠ 0 ∧ ex a = x
def DivisorOfProductFunction : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K), C.ι = (IntegerSubring₃ k').subtype → ∀ ex : F →+* K, (∀ a, C.co (ex a) = X.e a) →
        ∀ (m : DiscPoint b r →₀ ℤ) (a : F) (y : K), a ≠ 0 → ex a ∈ C.A → y ∈ C.B → U1 (ex a) → U1 y →
          m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ n.toNat) = ex a * y * m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ (-n).toNat) →
          IsPrincipalDivisorOf a (DiscPointDivisor Q m)
end PadicSections.G.LocalCurveModels
