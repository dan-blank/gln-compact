import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTower.DifferenceCorrespondence
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.SourceModel

noncomputable section

namespace PadicSections
namespace G
namespace FiniteFieldReductionSteps

open B HR ConstantCurveSections RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap

structure FiniteFieldReductionData {K : Type} [Field K] (p : ℕ) (H : Subgroup (HE.GK K)) (S0 : Set (ValuationSubring K))
    {F' : Type} [Field F'] (jF' : F' →+* kF (K := K) p) {nn : ℕ} (h : Fin nn → HE.Cl K) where
  K1 : IntermediateField K (HE.Cl K)
  fin : FiniteDimensional K K1
  k0 : Type
  [fk : Field k0]
  [fi : Finite k0]
  [ch : CharP k0 p]
  [al : Algebra k0 K1]
  ff : B.IsFunField k0 K1
  j0 : k0 →+* kF (K := K) p
  hj0 : ∀ c : k0, ((algebraMap k0 K1 c : K1) : HE.Cl K) = (j0 c : HE.Cl K)
  jF : F' →+* k0
  hjF : j0.comp jF = jF'
  h1 : Fin nn → K1
  hh1 : ∀ i, (h1 i : HE.Cl K) = h i
  fixH : ∀ gg : HE.GK K, (∀ x ∈ K1, gg x = x) → gg ∈ H
  y : K1
  Fs : Finset k0
  th : K1
  s : ℕ
  md : KummerReductionSourceData.IsMonogenicModelData k0 y Fs th
  gal : IsGalois (IntermediateField.adjoin k0 {y}) K1
  un : ∀ i, h1 i ≠ 0 ∧ ∀ v ∈ KummerReductionSourceData.PlacesOverSubfield (K := K1) k0, v ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 y Fs → v.valuation (h1 i) = 1
  h0 : ∀ i0 : Fin nn, i0.val = 0 → h1 i0 = y ^ (p ^ s)
  offS : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → w.comap (algebraMap K1 (HE.Cl K)) ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 y Fs →
    w ∈ GenusZeroPrimeToP.closurePlacesOffSet S0

attribute [instance] FiniteFieldReductionData.fk FiniteFieldReductionData.fi FiniteFieldReductionData.ch FiniteFieldReductionData.al

end FiniteFieldReductionSteps
end G
end PadicSections
