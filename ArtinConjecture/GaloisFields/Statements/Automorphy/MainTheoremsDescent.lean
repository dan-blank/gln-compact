import Mathlib
import ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
import ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import ArtinConjecture.GaloisFields.AutomorphicForms.Towers.PrimeRankDefs
import ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings

set_option autoImplicit false

open scoped NumberField Polynomial
open NumberField DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGalois.BEnd

def Sol (K0 L : Fld) : Prop := K0 ≤ L ∧ ∃ m, (derivedSeries (Gal K0) m).map (Gal K0).subtype ≤ Gal L

def TheoremB0_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (κ : ℕ), 0 < κ → p ^ 2 - 1 ∣ κ →
  ∀ [IsCMField d2.k], ∃ Tw : ArtinGalois.FieldTowers.Tower d2.k, Tw.N = p ∧ (∀ τ, Tw.l τ = stepWeights d3.b κ) ∧
    ∃ δ > (0 : ℝ), ∃ e0 : ℕ, ∀ e ≥ e0, δ * (Tw.Floor e).ncard ≤
      {t ∈ Tw.Floor e | ∃ f, Tw.Member e t f ∧ ∃ r : Rep p f.n,
        Linked d2.k d2.k' d3.ι d3.b κ d3.residualCharpoly d3.v0 d3.v1 f r}.ncard

def CycTower (T T' : Finset ℕ) (F : Fld) (m : ℕ) (t : ℕ → Fld) : Prop := t 0 = F ∧ ∀ i < m, ∃ e, e.Prime ∧
  CycExt e (t i) (t (i + 1)) ∧ (∀ l ∈ T, ∀ P, Over l P → ∀ g ∈ DecompositionGroupAt P ⊓ Gal (t i), ∀ x ∈ t (i + 1), g x = x) ∧
  ∃ l, l ∉ T' ∧ l.Prime ∧ ∃ P, Over l P ∧ ∃ g ∈ Ine P ⊓ Gal (t i), ∃ x ∈ t (i + 1), g x ≠ x

def LemmaB9_1 : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K' : Fld) [NumberField K'] (S0 : Finset ℕ) (r : Rep p n),
  IsTotallyComplexField K' → IsRep K' r → (∀ P : Ideal Zb, P.IsMaximal → Off S0 P → RegularReciprocity.St.UnrAt K' P r) →
  (∀ T T' : Finset ℕ, (∀ l ∈ T, l.Prime) → Disjoint T S0 → ∃ (m : ℕ) (t : ℕ → Fld), 0 < m ∧ CycTower T T' K' m t ∧
    ∃ (_ : NumberField (t m)) (S : RamanujanSelberg.RealIsobaricSum (t m)),
      (∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl (t m)), P.IsMaximal → (∃ l ∈ T, (l : Zb) ∈ P) → v.asIdeal = P.under (𝓞 (t m)) →
        ArtinGalois.Aut.Matches ι S r P v) ∧
      ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl (t m)), P.IsMaximal → Off B P → v.asIdeal = P.under (𝓞 (t m)) →
        ArtinGalois.Aut.Matches ι S r P v) →
  ∃ S : RamanujanSelberg.RealIsobaricSum K', ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl K'), P.IsMaximal → Off S0 P → v.asIdeal = P.under (𝓞 K') →
    ArtinGalois.Aut.Matches ι S r P v


section ten
open ArtinGalois.Loc
variable {p : ℕ} [Fact p.Prime]
def StepAt (k : Fld) (P : Ideal Zb) (b κ : ℕ) (U : Rep p (2 * b + 1)) : Prop :=
  ∀ j : Qb →+* Ql p, Ind j P → ∀ γ : Γ p, HasHodgeTateWeightMultiset (localGaloisSubgroup j k P) (pullbackToLocalGalois j U) γ (stepWeights b κ)
def SameBreaks {n : ℕ} (k : Fld) (P : Ideal Zb) (κ : ℕ) (U U' : Rep p n) : Prop :=
  ∀ j : Qb →+* Ql p, Ind j P → ∀ i, Break (localGaloisSubgroup j k P) (pullbackToLocalGalois j U) κ i ↔ Break (localGaloisSubgroup j k P) (pullbackToLocalGalois j U') κ i
end ten


def QuadraticCompositumIsBaseField : Prop := ∀ (d1 : I1) (d2 : I2 d1) [IsCMField d2.k], ArtinGalois.FieldTowers.BaseField' d2.k
def TheoremB0_3' : Prop := ∀ (L0 K0 : Fld), FinGal L0 → K0 ≤ L0 → ArtinGalois.Aut.Layer K0 → ArtinGalois.FieldTowers.InducibilityHypothesisPrimeRank L0 K0

section inputs
def InCycBC : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), IsTotallyComplexField F → (∃ e, e.Prime ∧ CycExt e F K) →
  ∀ f : RamanujanSelberg.Form F, ArtinGalois.Aut.Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, letI := ArtinGalois.alg h; ArtinGalois.Aut.WeakBC f S ∧
    ∀ (w : RamanujanSelberg.Pl K) (a : Multiset ℂ), RamanujanSelberg.Sat (w.under (𝓞 F)) f.φ a → S.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))
def CyclicWeakAutomorphicInduction : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), IsTotallyComplexField F → (∃ e, e.Prime ∧ CycExt e F K) →
  ∀ f : RamanujanSelberg.Form K, ArtinGalois.Aut.Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F, letI := ArtinGalois.alg h; ArtinGalois.Aut.WeakInd f S ∧
    ∀ (v : RamanujanSelberg.Pl F) (b : RamanujanSelberg.Pl K → Multiset ℂ),
      (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ RamanujanSelberg.Sat w f.φ (b w)) →
      S.HasIsobaricSatakeParameters v (∑ᶠ w ∈ {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))))
def StrongMultiplicityOneUnitarySums₂ : Prop := ∀ (k : Fld) [NumberField k] (S S' : RamanujanSelberg.RealIsobaricSum k), S.Unitary → S'.Unitary →
  (∀ i, ArtinGalois.Aut.Sph (S.f i).φ) → (∀ i, ArtinGalois.Aut.Sph (S'.f i).φ) →
  (∀ᶠ v in Filter.cofinite, ∀ a, ArtinGalois.Aut.IsobaricHasSatakeParameter S v a ↔ ArtinGalois.Aut.IsobaricHasSatakeParameter S' v a) →
  ∃ e : Fin S.r ≃ Fin S'.r, ∀ i, (S.f i).n = (S'.f (e i)).n ∧ S.x i = S'.x (e i) ∧
    ∀ᶠ v in Filter.cofinite, ∀ a, RamanujanSelberg.Sat v (S.f i).φ a ↔ RamanujanSelberg.Sat v (S'.f (e i)).φ a
end inputs

end ArtinGalois.BEnd
