import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke RP)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly Big IsUnitaryConjSelfDual apM c1)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄)
open AutomorphicTensorProduct (Isob CF cf WBC)
open BaseChangeAndInduction (isobaricInfinitesimalCharacter)
open AutomorphyLifting.E (IsAttachedHalfExponent hp)
noncomputable section
namespace TotallyRealModularity.G
variable {l : ℕ} [Fact l.Prime]
def IsSymmetricWeightPairOfParity (w : ℤ) (s : Multiset ℂ) : Prop := ∃ k : ℕ, 0 < k ∧ Even ((k : ℤ) - w) ∧ s = apM 2 k
def hw (q : ℕ) (w : ℤ) (s : Multiset ℂ) : ℂ[X] := (s.map fun α : ℂ => X - C ((q : ℂ) ^ ((w : ℂ) / 2) * α)).prod
def Sg {K : Fld} [NumberField K] (e : ℤ) (ω : Hecke K) : Prop := ∀ x : RP K → ℝˣ,
  ω.χ ((x, 1), 1) = ∏ v, (if 0 < (x v : ℝ) then 1 else -1 : ℂˣ) ^ e
def CentralCharacterAtInfinity : Prop := ∀ (w : ℤ) (K : Fld) [NumberField K] [IsTotallyReal K] (π : Cusp K (Fin 2)), π.Unitary →
  (∀ τ, IsSymmetricWeightPairOfParity w (π.inf τ)) → ∃ ω : Hecke K, π.IsCC ω ∧ Sg (w + 1) ω
def GaloisRepRegularParitiousWeight : Prop := ∀ (w : ℤ) (F : Fld) [NumberField F] [IsTotallyReal F] (π : Cusp F (Fin 2)) (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ), π.Unitary → (∀ τ, IsSymmetricWeightPairOfParity w (π.inf τ)) → ∃ R : Rep 2 (Ol l), IsRep (Gal F) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen R) ∧
    ∀ P (hP : P.IsMaximal), (l : Zb) ∉ P → Sph π P → UnramifiedWithFrobeniusCharpoly ι F P R (hp π w P hP)
def IsRegularPureWeight (w : ℤ) (h : HodgeTateWeightFamily l) : Prop := ∀ j, ∃ a b : ℤ, a < b ∧ a + b = w ∧ h j = {a, b}
def IsAttachedUnitaryOfWeight {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) (w : ℤ) (h : HodgeTateWeightFamily l) (R : Rep 2 (Ol l)) (π : Cusp K (Fin 2)) : Prop :=
  π.Unitary ∧ (∀ φ : Qb →+* ℂ, π.inf (φ.comp (algebraMap K Qb)) =
    (h (ι.symm.toRingHom.comp φ)).map fun x : ℤ => (w : ℂ) / 2 - x) ∧ IsAttachedHalfExponent π ι w R
def SolubleDescentRegularWeight : Prop := ∀ (l : ℕ) (w : ℤ) [Fact l.Prime] (F B : Fld) [NumberField F] [NumberField B] (ι : Ql l ≃+* ℂ) (h : HodgeTateWeightFamily l)
  (R : Rep 2 (Ol l)), IsRegularPureWeight w h → TR F → TR B → SolStep F B → IsRep (Gal F) R → AutomorphyLifting.UnrAe F R → Irr (Gal B) (red R) →
  (∃ π : Cusp B (Fin 2), IsAttachedUnitaryOfWeight ι w h R π) → ∃ π : Cusp F (Fin 2), IsAttachedUnitaryOfWeight ι w h R π
def SolWOf : Prop := GaloisRepRegularParitiousWeight → InfinitesimalCharWeakBaseChange → SolubleTowers.CyclicInductionAndBaseChange → TotallyRealAndCMFunctoriality.FunctorialityTheorems → CyclicBaseChange.BcF → TrEq → BaseChangeInductionTraces → SolubleDescentRegularWeight
def ResidualPotAutomorphyCyclotomicDegree (C : ℕ) (Q : ResidualMatrixCondition) : Prop := ∀ (l : ℕ) [Fact l.Prime] (F X : Fld) (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l)) k₀ Y,
  C < l → TR F → FiniteDimensional ℚ X → GalOver F X → LargeResidualData Q F ρb k₀ Y → (∀ g ∈ Gal F, ek l g * (ρb g).val.det = 1) →
  ∃ (K E₀ L : Fld) (_ : NumberField L) (_ : IsCMField L), L = K ⊔ E₀ ∧ GalOver F K ∧ TR K ∧ ImaginaryQuadratic E₀ ∧
    HasLargeImage₂ (Gal L) ρb k₀ Y ∧ IsResiduallyAutomorphicOverCM ι L ρb ∧ (Gal (cyc l)).relIndex (Gal L) = (Gal (cyc l)).relIndex (Gal F) ∧
    ∃ B : Fld, SolStep F B ∧ TR B ∧ B ≤ K ∧ B ≤ X ∧ LinearlyDisjointFromGalois B L X
def PotAutomorphyCyclotomicImplication : Prop := EllipticTateModule.T.TwistedModularCurvePoint → ModularityTotallyRealSubfields → LgK → IntersectionSolubleTotallyReal → CMCurveTorsionFieldSoluble → ChebotarevDegreeOne₂ → BcX → CuspCM → BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → BaseChangeAndInduction.Glob → ResidualPotAutomorphyCyclotomicDegree 6 entriesInPrimeField
structure PotCrystallineRegularWeightRep (w : ℤ) (h : HodgeTateWeightFamily l) (F : Fld) (R : Rep 2 (Ol l)) : Prop where
  rep : IsRep (Gal F) R
  ae : AutomorphyLifting.UnrAe F R
  odd : ∀ c, IsComplexConjugation₄ c → (gen R c).val.det = -1
  det : ∃ n : ℕ, 0 < n ∧ ∀ g ∈ Gal F, ((gen R g).val.det * eps l g ^ w) ^ n = 1
  hw : IsRegularPureWeight w h
  pcr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P R ∧ PadicHodge.D.dR 2 l F P R h
end TotallyRealModularity.G
