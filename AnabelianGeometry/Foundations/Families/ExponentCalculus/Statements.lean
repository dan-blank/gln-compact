import Mathlib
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

end HR
end G
end PadicSections
