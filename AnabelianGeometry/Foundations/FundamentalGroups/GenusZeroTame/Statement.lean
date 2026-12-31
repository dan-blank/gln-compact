import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Defs

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

def RedEq {K : Type} [Field K] (p : ℕ) (u : ValuationSubring (HE.Cl K)) (x : Option (HE.Cl K))
    (y : Option (HR.kF (K := K) p)) : Prop :=
  match x, y with
  | some x, some y => u.valuation (x - (y : HE.Cl K)) < 1
  | some x, none => 1 < u.valuation x
  | none, some _ => False
  | none, none => True

def Dat {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (p : ℕ) (π : E →* HE.GK K) (c : Fin n → π.ker) (u : ValuationSubring (HE.Cl K)) (d : ℕ)
    (b : Fin n → Option (HR.kF (K := K) p)) : Prop :=
  HE.DegIs p u d ∧ HR.PtNorm b ∧ (∀ i, Option.map (fun x => x ^ (p ^ d)) (b i) = b i) ∧
  ∃ al : PrimeToPTowerGaloisGroup p b ≃ₜ* π.ker, MarkP π.ker c p b al ∧
    ∃ ph : PrimeToPTowerField p b ≃+* PrimeToPTowerField p b, PrimeToCharFixesCoordinate p b ph ∧ PrimeToCharPowerOnConstants p b (p ^ d) ph ∧
    ∃ e : E, HE.Fr p (π e) u d ∧ IntertwinesConjugationPrimeToP π.ker p b ph al e

def Pts {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (p : ℕ) (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K)))
    (a : Fin n → Option (HE.Cl K)) : Prop :=
  HR.PtNorm a ∧ (∀ (g : HE.GK K) i, Option.map (⇑g) (a i) = a i) ∧
    ∃ T : Set (ValuationSubring K), T.Finite ∧ ∀ u ∈ PL, HE.below u ∉ T →
      ∀ (d : ℕ) (b : Fin n → Option (HR.kF (K := K) p)), Dat p π c u d b →
        ∃ σ : HR.kF (K := K) p ≃+* HR.kF (K := K) p, ∀ i, RedEq p u (a i) ((b i).map σ)

def closurePlacesOffSet {K : Type} [Field K] (S : Set (ValuationSubring K)) : Set (ValuationSubring (HE.Cl K)) :=
  {u | u ≠ ⊤ ∧ HE.below u ∉ S}

end GenusZeroPrimeToP
end G
end PadicSections
