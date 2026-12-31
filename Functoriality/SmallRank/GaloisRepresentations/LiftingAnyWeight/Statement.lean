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
def wD (ι : Ql l ≃+* ℂ) (e : ℕ) (w : HodgeTateWeightFamily l) (φ : Qb →+* ℂ) : Multiset ℂ :=
  (w (ι.symm.toRingHom.comp φ)).map fun x : ℤ => ((e - x : ℤ) : ℂ)
def WtEx : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) (R : Rep n (Ol l)) (h : HodgeTateWeightFamily l), 0 < n → CM (kp K) K →
  IsRep (Gal K) R → Irr (Gal K) (gen R) → Pol (kp K) K (eps l) (gen R) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.dR n l K P R h) → IsConjugateSymmetricWeights K (n - 1 : ℕ) h
structure AuxiliaryInducedCharacterData {c : ℕ} (L M Mt L₂ : Fld) [NumberField M] (σ : Fin c → G) (ι : Ql l ≃+* ℂ) (e : ℕ)
    (w : HodgeTateWeightFamily l) (D : Set (Ideal Zb)) (θ : G → (Ol l)ˣ) (W : Rep c (Ol l)) (χ : Cusp M (Fin 1)) :
    Prop where
  conjSelfDual₂ : IsUnitaryConjSelfDual χ
  att : PolarisedDeformation.IsAttachedIntegerExponent χ ι e (c1 θ)
  ind : TensorProductLifting.IsInd L M σ θ W
  rep : IsRep (Gal L) W
  pol : IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen W)
  polM : IsPolarisedOnTraces₂ (2 * e) (kp M) M (eps l) (gen (c1 θ))
  inf : ∃ b : (Qb →+* ℂ) → ℂ, ∀ φ, χ.inf (rsC M φ) = {b φ} ∧
    (Finset.univ.val.map fun j => b (φ.comp (σ j : Qb →+* Qb))) =
      wD ι e w φ
  auxiliary_property : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → IsUnlinkedPrincipalSeries χ P {fun g => ι ((θ g : Ol l) : Ql l)}
  out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph χ P ∧ Ine P ⊓ Gal L ≤ Gal Mt ∧
    ((l : Zb) ∉ P → Unram L P W)
  wild : ∀ P ∈ D, Wild L M Mt L₂ σ θ P
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt ∧ PadicHodge.D.cris c l L P W ∧
    PadicHodge.D.dR c l L P W w
def AbelianAutomorphicInductionAnyWeight : Prop := ∀ (l n c e' : ℕ) [Fact l.Prime] (L M : Fld) [NumberField L] [NumberField M] σ ι w θ
  (W : Rep c (Ol l)) χ (A : Cusp L (Fin n)) (ρ : Rep n (Ol l)), HarrisFieldsEveryRank c L M M L σ →
  AuxiliaryInducedCharacterData L M M L σ ι e' w ∅ θ W χ → 0 < n → IsUnitaryConjSelfDual A → A.IsRegularAlgebraic → IsAttachedHalfExponent A ι (hf n) ρ → n + 2 * e' = n * c →
  (∀ φ, (multisetSumset (A.inf (rsC L φ)) (wD ι e' w φ)).Nodup) → Irr (Gal M) (gen ρ) →
  ∃ B : Cusp L (Fin (n * c)), IsUnitaryConjSelfDual B ∧ B.IsRegularAlgebraic ∧ (∀ φ, B.inf (rsC L φ) = multisetSumset (A.inf (rsC L φ)) (wD ι e' w φ)) ∧
    IsAttachedHalfExponent B ι (hf (n * c)) (tn ρ W) ∧ ∀ P : Ideal Zb, P.IsMaximal → (Sph A P → Sph B P) ∧
      (loc L P ≤ Gal M → ∀ s (β : Fin s → ℕ), HasParahoricFixedVector A P β → HasParahoricFixedVector B P fun j => c * β j)
end AutomorphyLifting.X
end
end
