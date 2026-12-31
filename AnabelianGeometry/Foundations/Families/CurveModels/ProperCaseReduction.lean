import Mathlib
import AnabelianGeometry.Foundations.Families.CurveModels.PositiveGenusReduction

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

def DefinableValuesOnPlacesNoCusps {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* HE.GK K} (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
    (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (M : ℕ) : Subring ({s // s ∈ PL} → HE.Cl K) :=
  (definableFunctionRing (TypeFamilyOnPlaces C PL ze M M) 0).map
    (RingHom.pi fun s => (kF (K := K) p).subtype.comp
      (Pi.evalRingHom (fun _ => (TypeFamilyOnPlaces C PL ze M M).k) (placeAsSizeZeroObject M M s)))

def IsShiftedDatumProperCase {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* HE.GK K} (PL : Set (ValuationSubring (HE.Cl K))) (m₂ : ℕ) (C : CurveFamilyAnyGenus p l n K π)
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (D : HE.Datum K) : Prop :=
  ∃ I : GenusZeroMaximalIdealLemmas.In (K := K), (Set.range I.pl = PL ∧ ∀ m (ta : I.U → HE.Cl K), ta ∈ I.DF m ↔
      ∃ ta' ∈ DefinableValuesOnPlacesNoCusps C PL ze (m + m₂), ∀ u (hu : I.pl u ∈ PL), ta u = ta' ⟨I.pl u, hu⟩) ∧
    ∃ h : I.mm.IsMaximal, letI := I.residueFieldStructure h; ∃ e : D.Om ≃+* I.UnionResidueField, D.PL = Set.range I.pl ∧
    (∃ f : ℕ → ℕ, Monotone f ∧ (∀ m, (D.Km m).fixingSubgroup = Gla (f m + m₂) (f m + m₂)) ∧
      ∀ m, ∀ x ∈ D.Omm m, ∃ ta ∈ I.DF (f m), ∃ hta : ta ∈ I.UnionSubring, Ideal.Quotient.mk I.mm ⟨ta, hta⟩ = e x) ∧
    (∀ i (x : D.Om), x ∈ D.R i → ∀ ta : I.UnionSubring, Ideal.Quotient.mk I.mm ta = e x →
      I.AAu (fun u => D.ev i (I.pl u) x = (ta : I.U → HE.Cl K) u)) ∧
    ∀ (g : HE.GK K) (x : D.Om) (ta : I.UnionSubring), Ideal.Quotient.mk I.mm ta = e x →
      ∃ ta' : I.UnionSubring, (ta' : I.U → HE.Cl K) = I.tr g ta ∧ Ideal.Quotient.mk I.mm ta' = e (g • x)

def PrimitiveCompatibleInvariantProperCase {p l : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* HE.GK K} (_C : CurveFamilyAnyGenus p l 0 K π) (PL : Set (ValuationSubring (HE.Cl K)))
    (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) : Prop :=
  ∀ b s, 1 ≤ b → s ∈ PL → IsPrimitiveRoot (ze b s) (l ^ b) ∧ ze (b + 1) s ^ l = ze b s ∧
    (∀ g : HE.GK K, ze b (HE.act g s) = ze b s) ∧
    ∀ s' ∈ PL, ∀ (x : HPlace (kF (K := K) p) (_C.L s)) (x' : HPlace (kF (K := K) p) (_C.L s'))
      (alp : puncturedTowerGaloisGroup _C s ![x] ≃ₜ* puncturedTowerGaloisGroup _C s' ![x']) (f : π.ker),
      (∀ (sp : puncturedTowerGaloisGroup _C s ![x]) (si : towerGaloisGroup₂ (kF (K := K) p) (_C.L s) (_C.A s) l (Set.range (_C.S s)))
          (si' : towerGaloisGroup₂ (kF (K := K) p) (_C.L s') (_C.A s') l (Set.range (_C.S s'))),
          FrattiniFrame.IsRes l sp si → FrattiniFrame.IsRes l (alp sp) si' → _C.al s' si' = f * _C.al s si * f⁻¹) →
      ∀ (W : towerPlace (kF (K := K) p) (_C.L s) (_C.A s) l (FrattiniFrame.labelledPlaces (_C.S s) ![x]))
        (W' : towerPlace (kF (K := K) p) (_C.L s') (_C.A s') l (FrattiniFrame.labelledPlaces (_C.S s') ![x'])),
        twOverSet _ (_C.L s) {x} _ W.1 → twOverSet _ (_C.L s') {x'} _ W'.1 →
        (twStab W).map alp.toMulEquiv.toMonoidHom = twStab W' →
        ∀ sp, FrattiniFrame.IsCanonicalGeneratorAtLevel l b (ze b s) W sp ↔ FrattiniFrame.IsCanonicalGeneratorAtLevel l b (ze b s') W' (alp sp)

def R0 : Prop := UnitRootPart → GreenBrauerCharacters.Green → ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin 0 → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l 0 g π c PL ka S₀ →
    ∀ (C : CurveFamilyAnyGenus p l 0 K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
      (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p), C.g = g → IsCurveFamily p l 0 π c PL C Gla ze → PrimitiveCompatibleInvariantProperCase C PL ze →
    (∀ (_ : Fact l.Prime) (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 →
      FamilyCalculus p l 0 PP C PL Gla ze (smG C PL Gla ze) 1) →
    ∃ m₁, ∀ m₂, m₁ ≤ m₂ → ∀ D : HE.Datum K, HE.OmAx l D → HE.EvAx p D → IsShiftedDatumProperCase PL m₂ C Gla ze D →
      AllElementsConstant p D ∨ (HE.FirstRootCondition p l D ∧ HE.Rii p l D)

end HR
end G
end PadicSections
