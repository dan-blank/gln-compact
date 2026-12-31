import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open PolarisedDeformation (eta)
open EllipticTateModule (IsOpenKernelHom)
open TotallyRealModularity.SerreNebentypus (IsTeichmullerCharacter eQ)
open TotallyRealModularity.G (IsResiduallyAutomorphicOverCM LargeResidualData HasLargeImage₂ ResidualPotentialAutomorphy LgK entriesInPrimeField IsAttachedToParallelWeightForm ek)
noncomputable section
namespace TotallyRealModularity.H
variable {l : ℕ} [Fact l.Prime]
def ResidualPotAutomorphyPrimeField₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (F X : Fld) (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l)) k₀ Y,
  6 < l → TR F → FiniteDimensional ℚ X → GalOver F X → LargeResidualData entriesInPrimeField F ρb k₀ Y → (∀ g ∈ Gal F, ek l g * (ρb g).val.det = 1) →
  ∃ (K E₀ L : Fld) (_ : NumberField L) (_ : IsCMField L), L = K ⊔ E₀ ∧ GalOver F K ∧ TR K ∧ ImaginaryQuadratic E₀ ∧
    HasLargeImage₂ (Gal L) ρb k₀ Y ∧ IsResiduallyAutomorphicOverCM ι L ρb ∧ (Gal (cyc l)).relIndex (Gal L) = (Gal (cyc l)).relIndex (Gal F) ∧
    ∃ B : Fld, SolStep F B ∧ TR B ∧ B ≤ K ∧ B ≤ X ∧ LinearlyDisjointFromGalois B L X
structure PotCrystallineAnyRamificationRep (F : Fld) (R : Rep 2 (Ol l)) : Prop where
  rep : IsRep (Gal F) R
  ae : AutomorphyLifting.UnrAe F R
  pcr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P R ∧ PadicHodge.D.dR 2 l F P R (eta l 2)
end TotallyRealModularity.H
