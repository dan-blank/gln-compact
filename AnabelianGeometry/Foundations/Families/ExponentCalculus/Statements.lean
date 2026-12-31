import Mathlib
import AnabelianGeometry.Foundations.Families.DefinableFunctions.WitnessesAndSums
import AnabelianGeometry.Foundations.Families.DefinableFunctions.ValuesClosureProperties
import AnabelianGeometry.Foundations.Families.CurveModels.PrincipalDivisorFamilies

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

structure ExponentCalculusContext (p l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) where
  C : CurveFamilyAnyGenus p l n K π
  PL : Set (ValuationSubring (HE.Cl K))
  Gla : ℕ → ℕ → Subgroup (HE.GK K)
  ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p
  m : ℕ
  b : ℕ
  PP : ValuationSubring Qb
  RR : (r : ℕ) → Subring (PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → UnitsGroupRing₂)
  r₀ : ℕ
  AF : Filter ((s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1)))
  io : ValuationSubring (HE.Cl K) → kF (K := K) p →+* IsLocalRing.ResidueField PP
  te : (IsLocalRing.ResidueField PP)ˣ →* Qbˣ
  om : Qbˣ
  q' : ℕ
  A' : ℕ
  c : Fin n ⊕ Fin r₀

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

def ExponentCalculusHypotheses (X : ExponentCalculusContext p l n π) : Prop :=
  p.Prime ∧ l.Prime ∧ p ≠ l ∧ X.PP.valuation (p : Qb) < 1 ∧ 1 ≤ X.b ∧
  X.q' = p ^ ab p l X.b - 1 ∧ X.q' = l ^ X.b * X.A' ∧ ¬ l ∣ X.A' ∧ 1 < X.q' ∧
  Function.Injective X.te ∧
  (∀ a, uMap X.PP (MonoidAlgebra.single (X.te a) 1) = MonoidAlgebra.single a 1) ∧
  IsPrimitiveRoot (X.om : Qb) (l ^ X.b) ∧
  (∀ᶠ o in X.AF, ∃ h : X.io o.1.1 (X.ze X.b o.1.1) ≠ 0, X.te (Units.mk0 _ h) = X.om) ∧
  GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses (TypeFamilyOnPlaces X.C X.PL X.ze X.m X.b) ∧
  (CurveFamilyPointData X.C X.PL X.Gla X.m X.b).HasPeriodicPoints ∧ (∃ r₁, ACalc2 X.PP (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) r₁ X.RR) ∧
  X1 X.C X.PL X.Gla X.m X.b X.PP X.RR X.r₀ X.AF ∧ X2 X.C X.PL X.Gla X.ze X.m X.b X.PP X.RR X.r₀ X.AF ∧
  X3 X.C X.PL X.Gla X.m X.b X.PP X.RR X.r₀ X.AF ∧ X4 X.C X.PL X.Gla X.ze X.m X.b X.PP X.RR ∧ AdmissibleFunctionsRingFixedSum ∧
  X5 X.C X.PL X.ze X.m X.b ∧ MemberFrobeniusRelations X.C X.PL X.ze X.m X.b X.Gla ∧ WitnessPlacesFrobeniusBijection X.C X.PL X.m X.b X.Gla

abbrev brB (X : ExponentCalculusContext p l n π) {N : ℕ}
    (be : (s : {s // s ∈ X.PL}) → (Fin N → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p) :
    PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 N → UnitsGroupRing₂ :=
  teichmullerBracket X.C X.PL X.Gla X.m X.b X.PP X.io X.te X.q' be

end HR
end G
end PadicSections
