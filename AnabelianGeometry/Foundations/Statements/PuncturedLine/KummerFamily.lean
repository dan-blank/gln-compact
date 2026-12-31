import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.FrobeniusDensity
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Density
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.CrossedMaps

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

def MarkedProLDatum {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ} (p l : ℕ)
    (π : E →* HE.GK K) (c : Fin n → π.ker) (u : ValuationSubring (HE.Cl K)) (d : ℕ)
    (b : Fin n → Option (HR.kF (K := K) p)) (al : HR.MarkedLineGaloisGroup l b ≃ₜ* π.ker) : Prop :=
  HE.DegIs p u d ∧ HR.PtNorm b ∧ (∀ i, Option.map (fun x => x ^ (p ^ d)) (b i) = b i) ∧
  HR.Mark π.ker c l b al ∧ ∃ ph : HR.MarkedLineTower l b ≃+* HR.MarkedLineTower l b, HR.FixesLineCoordinate l b ph ∧ HR.ActsAsPowOnConstants l b (p ^ d) ph ∧
    ∃ e : E, HE.Fr p (π e) u d ∧ HR.Rel π.ker l b ph al e

def ProLDatumRelation {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ} (p l : ℕ)
    (π : E →* HE.GK K) (c : Fin n → π.ker) (u : ValuationSubring (HE.Cl K)) (d : ℕ)
    (b : Fin n → Option (HR.kF (K := K) p)) : Prop :=
  ∃ al, MarkedProLDatum p l π c u d b al

def CofN (C : ∀ (p l : ℕ) (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (n : ℕ), (Fin n → π.ker) →
    Set (ValuationSubring K) → Prop) : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (c : Fin n → π.ker) (S : Set (ValuationSubring K)), S.Finite → HR.InertiaInnerOutside π S →
  (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∃ d b, ProLDatumRelation p l π c u d b) → C p l K E π n c S


abbrev PointsAtPlaces (p : ℕ) (K : Type) [Field K] (n : ℕ) : Type :=
  ValuationSubring (HE.Cl K) → Fin n → Option (HR.kF (K := K) p)

abbrev KummerFamily (K : Type) [Field K] (n : ℕ) : Type := Fin n × Fin n × Fin n → ℕ → HE.GK K → HE.Cl K

def IsEquivariantPoints (p : ℕ) (S : Set (ValuationSubring K)) {n : ℕ} (bU : PointsAtPlaces p K n) : Prop :=
  ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, (∃ d : ℕ, HE.DegIs p u d ∧
      ∀ i, Option.map (fun x => x ^ (p ^ d)) (bU u i) = bU u i) ∧ HR.PtNorm (bU u) ∧
    ∀ (g : HE.GK K) i, Option.map (fun x => ((x : HR.kF (K := K) p) : HE.Cl K)) (bU (HE.act g u) i) =
      Option.map (fun x => g ((x : HR.kF (K := K) p) : HE.Cl K)) (bU u i)

def IsKummerFamily (p l : ℕ) (S : Set (ValuationSubring K)) {n : ℕ} (bU : PointsAtPlaces p K n) (kl : KummerFamily K n) : Prop :=
  (∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∀ c : ℕ,
    (∀ g, kl x c g ^ (l ^ c) = 1) ∧
    (∃ N : Subgroup (HE.GK K), IsOpen (N : Set (HE.GK K)) ∧ ∀ g, ∀ h ∈ N, kl x c (g * h) = kl x c g) ∧
    (∀ g h, kl x c (g * h) = kl x c g * g (kl x c h)) ∧
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → HE.below w ∉ S → ∀ g, HE.InertAt g w → kl x c g = 1) ∧
    ∀ g, kl x (c + 1) g ^ l = kl x c g) ∧
  ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∀ d : ℕ, HE.DegIs p u d → ∀ D c : ℕ, 0 < D → d ∣ D → l ^ c ∣ p ^ D - 1 →
    ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∀ g, HE.Fr p g u D →
      kl x c g = ((GenusZeroPrimeToP.xOf (bU u) x : HR.kF (K := K) p) : HE.Cl K) ^ ((p ^ D - 1) / l ^ c)

abbrev RepresentationClauseType : Type 1 := ∀ (p l : ℕ) (K : Type) [Field K] (S : Set (ValuationSubring K)) (n : ℕ),
  PointsAtPlaces p K n → Prop

def KummerDatumAtPlaces {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ} (p l : ℕ)
    (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K)) (bU : PointsAtPlaces p K n)
    (kl : KummerFamily K n) : Prop :=
  ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∃ (d : ℕ) (b : Fin n → Option (HR.kF (K := K) p)) (al : HR.MarkedLineGaloisGroup l b ≃ₜ* π.ker),
    MarkedProLDatum p l π c u d b al ∧ ∃ σ : HR.kF (K := K) p ≃+* HR.kF (K := K) p,
    (∀ i, bU u i = (b i).map σ) ∧
    ∀ cc : ℕ, ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∀ y : HR.MarkedLineTower l b,
      y ^ (l ^ cc) = HR.tM l b - HR.cM l b ((b x.1).getD 0) → ∀ g : HE.GK K, GenusZeroPrimeToP.FixesConstants₂ p g →
      ∀ e e' : E, π e = g → π e' = g → GenusZeroPrimeToP.NormalizesCuspSubgroup π c x.2.1 e → GenusZeroPrimeToP.NormalizesCuspSubgroup π c x.2.2 e' →
      ∀ τ : HR.MarkedLineGaloisGroup l b, ((al τ : π.ker) : E) = e * e'⁻¹ → ∀ ζ : HR.kF (K := K) p,
      τ y = HR.cM l b ζ * y → kl x cc g = ((σ ζ : HR.kF (K := K) p) : HE.Cl K)

def S1 (RP : RepresentationClauseType) : Prop :=
  CofN fun p l K _ E _ _ _ π n c S => ∃ (bU : PointsAtPlaces p K n) (kl : KummerFamily K n),
    IsEquivariantPoints p S bU ∧ IsKummerFamily p l S bU kl ∧ RP p l K S n bU ∧ KummerDatumAtPlaces p l π c S bU kl

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
