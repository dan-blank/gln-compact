import Functoriality.SmallRank.Statements.SymmetricPowerDeduction.GaloisHypotheses
open NumberField IsDedekindDomain Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData

def PaddingLemma (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (n N : ℕ) (b : ℝ), 0 ≤ b → n ≤ N → (2 * N + 1).Prime →
  ∃ L : ℕ, ∀ (v₀ : TotallyRealFieldFinitePlace K) (lam : TotallyRealFieldInfinitePlace K → Fin N → ℕ) (φ : W.Fam K), Dv v₀ 2 →
    (∀ v, Spread L (lam v)) → Datum n b φ → FamilyTwistsEntireWithFunctionalEq N lam v₀ φ →
    ∃ S : W.IsobaricSumRealShifts K, isobaricRank S = n ∧ ∀ v : TotallyRealFieldFinitePlace K, v ≠ v₀ → WeaklyMatchesAtPlace φ S v

def IsobaricParameterComparison (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (n : ℕ) (b : ℝ) (φ : W.Fam K) (S : W.IsobaricSumRealShifts K),
  Datum n b φ → (∀ v : TotallyRealFieldFinitePlace K, sup (isobaricParameter S (.inl v)) = sup (φ (.inl v))) →
  (∀ μ : W.Cusp K, W.rank μ = 1 → HasMeromorphicFunctionalEq (tensorFamily₂ φ (W.par μ))) →
  ∀ v : TotallyRealFieldInfinitePlace K, realPlaceExponents (isobaricParameter S) v = realPlaceExponents φ v ∧
    (Unitary S → Small (φ (.inr v)) → isobaricParameter S (.inr v) = φ (.inr v))

def WeakTensorProductTransfer (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (π₁ π₂ : W.Cusp K), ∃ S : W.IsobaricSumRealShifts K,
  isobaricRank S = W.rank π₁ * W.rank π₂ ∧ (∀ v, WeaklyMatchesAtPlace (tensorFamily₂ (W.par π₁) (W.par π₂)) S v) ∧
  (TemperedAlmostEverywhere π₁ ∨ TemperedAlmostEverywhere π₂ → Unitary S) ∧
  ∀ v : TotallyRealFieldInfinitePlace K, realPlaceExponents (isobaricParameter S) v = realPlaceExponents (tensorFamily₂ (W.par π₁) (W.par π₂)) v ∧
    (Unitary S → Small (tensorFamily₂ (W.par π₁) (W.par π₂) (.inr v)) →
      isobaricParameter S (.inr v) = tensorFamily₂ (W.par π₁) (W.par π₂) (.inr v))

end SymmetricPowerDeduction
