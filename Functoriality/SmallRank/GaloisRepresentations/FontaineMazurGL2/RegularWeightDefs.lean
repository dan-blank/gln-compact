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
def hw (q : ℕ) (w : ℤ) (s : Multiset ℂ) : ℂ[X] := (s.map fun α : ℂ => X - C ((q : ℂ) ^ ((w : ℂ) / 2) * α)).prod
def IsRegularPureWeight (w : ℤ) (h : HodgeTateWeightFamily l) : Prop := ∀ j, ∃ a b : ℤ, a < b ∧ a + b = w ∧ h j = {a, b}
def IsAttachedUnitaryOfWeight {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) (w : ℤ) (h : HodgeTateWeightFamily l) (R : Rep 2 (Ol l)) (π : Cusp K (Fin 2)) : Prop :=
  π.Unitary ∧ (∀ φ : Qb →+* ℂ, π.inf (φ.comp (algebraMap K Qb)) =
    (h (ι.symm.toRingHom.comp φ)).map fun x : ℤ => (w : ℂ) / 2 - x) ∧ IsAttachedHalfExponent π ι w R
structure PotCrystallineRegularWeightRep (w : ℤ) (h : HodgeTateWeightFamily l) (F : Fld) (R : Rep 2 (Ol l)) : Prop where
  rep : IsRep (Gal F) R
  ae : AutomorphyLifting.UnrAe F R
  odd : ∀ c, IsComplexConjugation₄ c → (gen R c).val.det = -1
  det : ∃ n : ℕ, 0 < n ∧ ∀ g ∈ Gal F, ((gen R g).val.det * eps l g ^ w) ^ n = 1
  hw : IsRegularPureWeight w h
  pcr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P R ∧ PadicHodge.D.dR 2 l F P R h
end TotallyRealModularity.G
