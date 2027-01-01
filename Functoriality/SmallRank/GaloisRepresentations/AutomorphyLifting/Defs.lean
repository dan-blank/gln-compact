import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.IrreducibleReductionStatement

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis.LinkedSegments (supp)

noncomputable section
namespace AutomorphyLifting
open PolarisedDeformation
structure IsDefiniteUnitaryBaseField (l N : ℕ) (K : Fld) : Prop where
  fd : Fd K
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P ∧
    ∃ P' : Ideal Zb, P'.IsMaximal ∧ (l : Zb) ∈ P' ∧ ¬ Same (kp K) P P'
  q : ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ (N + 1) ^ 2 ≤ GaloisComparison.qq K P
  d : N + 4 ≤ Module.finrank ℚ K
variable {l n : ℕ} [Fact l.Prime]
def UnrAe (K : Fld) (R : Rep n (Ol l)) : Prop := ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P R
def HasFiniteInertiaImageAwayFromEll (K : Fld) (R : Rep n (Ol l)) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, R g = 1
structure IsPolarisedLift (K : Fld) (R r : Rep n (Ol l)) : Prop where
  rep : IsRep (Gal K) R
  pol : Pol (kp K) K (eps l) (gen R)
  iso : Iso (Gal K) (red R) (red r)
  ae : UnrAe K R
  big : Big K (red R)
def LocalGlobalCompatibleAwayFromEll {K : Fld} [NumberField K] (π : Cusp K (Fin n)) (ι : Ql l ≃+* ℂ) (R : Rep n (Ol l)) : Prop :=
  Pol (kp K) K (eps l) (gen R) ∧ ∀ P hP, (l : Zb) ∉ P →
    (Sph π P → UnramifiedWithFrobeniusCharpoly ι K P R (hp π (hf n) P hP)) ∧ (Spl K P → (∀ X, IsUnlinkedPrincipalSeries π P X → InT ι K P R X) ∧
      ∀ ξ : Fin n → BaseChangeAndInduction.Chr (pt K P hP), (∀ i, Continuous (ξ i)) →
        supp (clP π P hP) = Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) → (∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu _ 1) →
        (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal K, R g ^ e = 1) ∧ ∀ g : (pt K P hP).W,
          ι (gen R g).val.trace = ∑ i, WeilDeligneTheory.chQ (pt K P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (n : ℂ)) / 2)) g)

def GaloisRepresentationExistsOddRank : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n)), Odd n → Fd K →
  IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → (∃ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) ∧
    ∀ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) → LocalGlobalCompatibleAwayFromEll π ι R
def CrystallineWeightZeroOddRank : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n)) (R : Rep n (Ol l)),
  Rg π → π.Wt 0 → IsDefiniteUnitaryBaseField l n K → IsAttachedIntegerExponent π ι (hf n) R → Irr (Gal K) (red R) →
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P → TameTaylorWilesSystems.Box n (n - 1) K P R

end AutomorphyLifting
