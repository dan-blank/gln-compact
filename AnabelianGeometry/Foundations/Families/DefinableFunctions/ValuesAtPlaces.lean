import Mathlib
import AnabelianGeometry.Foundations.Families.CurveModels.PositiveGenusReduction
import AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.Statement
import AnabelianGeometry.Foundations.Families.DefinableFunctions.AbstractPoints

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame


variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}
  (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K))) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
  (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (m b : ℕ)

def plH (w : FrobeniusWitness C PL Gla m b) : CuspOrPoint (CurveFamilyPointData C PL Gla m b) n w → HPlace (kF (K := K) p) (C.L w.s) :=
  Sum.elim (C.S w.s) fun V => ⟨V.1, V.2.2.1, V.2.1⟩

def tsub {N : ℕ} (t : PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 N) : {s // s ∈ PL} := ⟨t.1.1.s, t.1.1.hs⟩

def furtherPlacesOnCurve {N : ℕ} (t : PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 N) : Fin N → HPlace (kF (K := K) p) (C.L t.1.1.s) :=
  fun j => plH C PL Gla m b t.1.1 (t.2 j)

def objectShapePlaces {F : Fam} {N r : ℕ} (o : MarkedFamilyMember F) (h : o.s = r) (sh : Fin N → Fin F.n ⊕ Fin r) :
    Fin N → HPlace F.k (F.L o.i) :=
  fun j => Sum.elim (F.S o.i) (fun a => o.P (Fin.cast h.symm a)) (sh j)

def DXf (N : ℕ) : Set ((s : {s // s ∈ PL}) → (Fin N → HPlace (kF (K := K) p) (C.L s.1)) → kF (K := K) p) :=
  {ta | ∀ (r : ℕ) (sh : Fin N → Fin n ⊕ Fin r),
    (fun o : MarkedFamilyMember (TypeFamilyOnPlaces C PL ze m b) => if h : o.s = r then ta o.i (objectShapePlaces o h sh) else 0) ∈ definableFunctionRing (TypeFamilyOnPlaces C PL ze m b) r}

variable (PP : ValuationSubring Qb) (RR : (r : ℕ) → Subring (PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → UnitsGroupRing₂)) (r₀ : ℕ)
  (AF : Filter ((s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1))))

def SupportedFixedPointFunctions (N : ℕ) : Set (PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 (r₀ + N) → UnitsGroupRing₂) :=
  {φ | (∀ t, ∀ y ∈ (φ t).coeff.support, (y : Qb) ∈ PP) ∧ ∃ e ∈ AdmissibleFunctionsWithPlaces (CurveFamilyPointData C PL Gla m b) n RR (r₀ + N) 0,
    ∀ᶠ o in AF, ∀ t ∈ FixedPointsWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 (r₀ + N),
      (⟨tsub C PL Gla m b t, fun j => furtherPlacesOnCurve C PL Gla m b t (Fin.castAdd N j)⟩ :
        (s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1))) = o →
      uMap PP (φ t) = uMap PP (e t)}

end HR
end G
end PadicSections
