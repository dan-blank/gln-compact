import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
export AutomorphyLiftingStatement (Iso)
variable {l : ℕ} [Fact l.Prime]
def IsConjugateSymmetricWeights (K : Fld) (f : ℤ) (w : HodgeTateWeightFamily l) : Prop := ∀ τ : Qb →+* Ql l, (∀ g ∈ Gal K, w (τ.comp (g : Qb →+* Qb)) = w τ) ∧
  ∀ s ∈ Gal (kp K), s ∉ Gal K → w (τ.comp (s : Qb →+* Qb)) = (w τ).map (f - ·)
def WtEx : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) (R : Rep n (Ol l)) (h : HodgeTateWeightFamily l), 0 < n → CM (kp K) K →
  IsRep (Gal K) R → Irr (Gal K) (gen R) → Pol (kp K) K (eps l) (gen R) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.dR n l K P R h) → IsConjugateSymmetricWeights K (n - 1 : ℕ) h
end AutomorphyLifting.X
end
end
