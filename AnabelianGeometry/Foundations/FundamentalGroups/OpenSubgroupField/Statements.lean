import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FixedFieldFixing

noncomputable section

namespace PadicSections
namespace G
namespace OpenSubgroupUniqueness

open IntermediateField

variable {K : Type} [Field K]

def SeparableFixedFieldOfSubgroup (H : Subgroup (HE.GK K)) : IntermediateField K (HE.Cl K) :=
  fixedField H ⊓ separableClosure K (HE.Cl K)

def HyperbolicSectionFirstStatement : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) → H.Normal →
    FiniteDimensional K (SeparableFixedFieldOfSubgroup H) ∧ IsGalois K (SeparableFixedFieldOfSubgroup H) ∧ (SeparableFixedFieldOfSubgroup H).fixingSubgroup = H ∧
    ∃ ka' : Subfield (SeparableFixedFieldOfSubgroup H), Finite ka' ∧ B.IsFunField ka' (SeparableFixedFieldOfSubgroup H)

def GaloisInclusionOfSubgroup {H : Subgroup (HE.GK K)} (j : HE.Cl (SeparableFixedFieldOfSubgroup H) ≃ₐ[SeparableFixedFieldOfSubgroup H] HE.Cl K) (g : HE.GK (SeparableFixedFieldOfSubgroup H)) : HE.GK K :=
  ((j.symm.trans g).trans j).restrictScalars K

def transportClosureValuationSubring {H : Subgroup (HE.GK K)} (j : HE.Cl (SeparableFixedFieldOfSubgroup H) ≃ₐ[SeparableFixedFieldOfSubgroup H] HE.Cl K) (u : ValuationSubring (HE.Cl (SeparableFixedFieldOfSubgroup H))) :
    ValuationSubring (HE.Cl K) :=
  u.comap (j.symm : HE.Cl K →+* HE.Cl (SeparableFixedFieldOfSubgroup H))

def ClosureIdentificationOverFixedField : Prop :=
  ∀ (K : Type) [Field K] (H : Subgroup (HE.GK K)), Nonempty (HE.Cl (SeparableFixedFieldOfSubgroup H) ≃ₐ[SeparableFixedFieldOfSubgroup H] HE.Cl K)

def GaloisGroupFixedFieldEmbedding : Prop :=
  ∀ (K : Type) [Field K] (H : Subgroup (HE.GK K)), IsOpen (H : Set (HE.GK K)) →
    ∀ j : HE.Cl (SeparableFixedFieldOfSubgroup H) ≃ₐ[SeparableFixedFieldOfSubgroup H] HE.Cl K,
    (∀ g₁ g₂, GaloisInclusionOfSubgroup j (g₁ * g₂) = GaloisInclusionOfSubgroup j g₁ * GaloisInclusionOfSubgroup j g₂) ∧ Topology.IsEmbedding (GaloisInclusionOfSubgroup j) ∧
      Set.range (GaloisInclusionOfSubgroup j) = H

def ValuationPullbackCompatibility : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] (H : Subgroup (HE.GK K)) (j : HE.Cl (SeparableFixedFieldOfSubgroup H) ≃ₐ[SeparableFixedFieldOfSubgroup H] HE.Cl K),
    (∀ g u, transportClosureValuationSubring j (HE.act g u) = HE.act (GaloisInclusionOfSubgroup j g) (transportClosureValuationSubring j u)) ∧
    (∀ g u n, HE.Fr p g u n ↔ HE.Fr p (GaloisInclusionOfSubgroup j g) (transportClosureValuationSubring j u) n) ∧
    (∀ g u, HE.InertAt g u ↔ HE.InertAt (GaloisInclusionOfSubgroup j g) (transportClosureValuationSubring j u)) ∧
    (∀ x, x ∈ HE.kSet (K := SeparableFixedFieldOfSubgroup H) p ↔ j x ∈ HE.kSet (K := K) p) ∧
    (∀ u, HE.below (transportClosureValuationSubring j u) = (HE.below u).comap (algebraMap K (SeparableFixedFieldOfSubgroup H))) ∧
    (∀ u, u = ⊤ ↔ transportClosureValuationSubring j u = ⊤)

end OpenSubgroupUniqueness
end G
end PadicSections
