import Mathlib
import AnabelianGeometry.Foundations.Curves.TowerPoints.ResiduePoints
import AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusCoordinate
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.CoordinateChange
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Statement
import AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Gluing

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTowerPoints

open B HR GenusZeroSpecialisation Fin0 MoebiusChainField

def Sim {K : Type} [Field K] {l : ℕ} (V V' : ValuationSubring (TM K l)) : Prop :=
  ∀ (z : TM K l) (S : Set (Option (HE.Cl K))) (γ : HE.Cl K),
    Chain l (GenusZeroFrobeniusCriterion.a3 K) (z : AlgebraicClosure (RatFunc (HE.Cl K))) S →
    (V.valuation (z - cM l (GenusZeroFrobeniusCriterion.a3 K) γ) < 1 ↔ V'.valuation (z - cM l (GenusZeroFrobeniusCriterion.a3 K) γ) < 1)

def C0 : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ u : ValuationSubring (HE.Cl K), u.valuation (l : HE.Cl K) = 1 →
  ∀ A : Subring (TM K l), (∀ c ∈ u, cM l (GenusZeroFrobeniusCriterion.a3 K) c ∈ A) → tM l (GenusZeroFrobeniusCriterion.a3 K) ∈ A →
    (tM l (GenusZeroFrobeniusCriterion.a3 K))⁻¹ ∈ A → (1 - tM l (GenusZeroFrobeniusCriterion.a3 K))⁻¹ ∈ A → (∀ y : TM K l, y ^ l ∈ A → y ∈ A) →
    ∀ (z : TM K l) (S : Set (Option (HE.Cl K))),
      Chain l (GenusZeroFrobeniusCriterion.a3 K) (z : AlgebraicClosure (RatFunc (HE.Cl K))) S → none ∈ S ∧ some 0 ∈ S ∧
      ∀ c, some c ∈ S → c ∈ u ∧ (∀ c', some c' ∈ S → c ≠ c' → u.valuation (c - c') = 1) ∧
        z - cM l (GenusZeroFrobeniusCriterion.a3 K) c ∈ A ∧ ∃ y ∈ A, (z - cM l (GenusZeroFrobeniusCriterion.a3 K) c) * y = 1

def C1 : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ u : ValuationSubring (HE.Cl K), u.valuation (l : HE.Cl K) = 1 →
  ∀ (V : ValuationSubring (TM K l)) (x : HE.Cl K), LiesOverResiduePoint l u V x →
    (∀ (z : TM K l) (S : Set (Option (HE.Cl K))),
      Chain l (GenusZeroFrobeniusCriterion.a3 K) (z : AlgebraicClosure (RatFunc (HE.Cl K))) S →
      ∃ γ : HE.Cl K, u.valuation γ = 1 ∧ V.valuation (z - cM l (GenusZeroFrobeniusCriterion.a3 K) γ) < 1) ∧
    (∀ f ∈ (Tpi K l).ker, Sim (V.comap f.1.2.toRingHom) V → f = 1) ∧
    ∀ e : TripodPairGroup K l, PreservesValuationSubring e V → HE.InertAt (Tpi K l e) u → ∀ f ∈ (Tpi K l).ker, e * f = f * e

def C3 : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ u : ValuationSubring (HE.Cl K), u.valuation (l : HE.Cl K) = 1 →
  ∀ (V V' : ValuationSubring (TM K l)) (x x' : HE.Cl K), LiesOverResiduePoint l u V x → LiesOverResiduePoint l u V' x' →
    u.valuation (x - x') < 1 → ∃ f ∈ (Tpi K l).ker, Sim (V.comap f.1.2.toRingHom) V'

def P0 : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ x : K, x ≠ 0 → x ≠ 1 → ∃ (V : ValuationSubring (TM K l)) (s : (⊤ : Subgroup (HE.GK K)) →* TripodPairGroup K l),
    LiesOverResiduePoint l ⊤ V (algebraMap K (HE.Cl K) x) ∧ Continuous s ∧
    ∀ g, Tpi K l (s g) = (g : HE.GK K) ∧ PreservesValuationSubring (s g) V

def P1 : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  (∀ (u : ValuationSubring (HE.Cl K)) (V : ValuationSubring (TM K l)) (x : HE.Cl K),
    IsOverResiduePoint l u V x → LiesOverResiduePoint l u V x) ∧
  ∀ (V : ValuationSubring (TM K l)) (x : HE.Cl K) (u : ValuationSubring (HE.Cl K)), LiesOverResiduePoint l ⊤ V x →
    u.valuation x = 1 → u.valuation (1 - x) = 1 → ∃ V₁ : ValuationSubring (TM K l), LiesOverResiduePoint l u V₁ x ∧
    ∀ e : TripodPairGroup K l, PreservesValuationSubring e V → (∀ c, Tpi K l e c ∈ u ↔ c ∈ u) → PreservesValuationSubring e V₁

end TwoAdicTowerPoints
end G
end PadicSections
