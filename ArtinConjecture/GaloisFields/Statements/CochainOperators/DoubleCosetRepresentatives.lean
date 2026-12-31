import Mathlib
import ArtinConjecture.GaloisFields.Statements.CochainOperators.ResidueDegreeOne
import ArtinConjecture.GaloisFields.Statements.CochainOperators.LocalNorm
import ArtinConjecture.GaloisFields.Statements.CochainOperators.SamePlaceCommutation
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory
def RepsEx : Prop := ∀ (B : Base) (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D)), IsOpen (U : Set (FiniteAdelicGL₁₁ D)) → IsCompact (U : Set (FiniteAdelicGL₁₁ D)) →
  ∀ t : FiniteAdelicGL₁₁ D, ∃ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D U t Rs ∧ ∀ x ∈ Rs, x * t⁻¹ ∈ U
def AdLoc : Prop := ∀ (B : Base) (D : Datum B) (γ : AbsGaloisRat) (hγ : GalK D γ) a, AdExt D γ hγ a → ∀ w : RamanujanSelberg.Pl D.K,
  ∃ (w' : RamanujanSelberg.Pl D.K) (e : w.adicCompletion D.K ≃+* w'.adicCompletion D.K), Continuous e ∧
    (∀ x : D.K, e (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) ∧
    ∀ z : FiniteAdeleRing (𝓞 D.K) D.K, RestrictedProduct.evalRingHom _ w' (a z) = e (RestrictedProduct.evalRingHom _ w z)
def StrSwap : Prop := ∀ (B : Base) (D : Datum B) (γ : AbsGaloisRat) (hγ : GalK D γ) (w w' : RamanujanSelberg.Pl D.K)
  (e : w.adicCompletion D.K ≃+* w'.adicCompletion D.K), Continuous e → (∀ x : D.K, e (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) →
  ((B.p : 𝓞 D.K) ∈ w.asIdeal ∨ ∃ i n, PlaceLiesAbove w (D.q i n)) →
  (Str D w' ↔ (Str D w ↔ FixesBaseFieldPointwise (B := B) γ))
def GaloisNebentypusOfLocalNorm : Prop := AdLoc → StrSwap → LocNorm → GaloisInvariantInverseNebentypus
def IntegralBlockLevi {B : Base} (D : Datum B) (w : RamanujanSelberg.Pl D.K) (k : ℕ) : Set (GL (Fin D.N) (w.adicCompletion D.K)) :=
  {g | g ∈ IntegralGeneralLinear₃ D w ∧ ∀ i j : Fin D.N, (i.val < k ↔ ¬ j.val < k) → g.val i j = 0}
def IsLeviDoubleCosetRepresentatives {B : Base} (D : Datum B) (w : RamanujanSelberg.Pl D.K) (k : ℕ) (d : GL (Fin D.N) (w.adicCompletion D.K))
    (Rs : Finset (GL (Fin D.N) (w.adicCompletion D.K))) : Prop :=
  (∀ x ∈ Rs, ∃ u ∈ IntegralBlockLevi D w k, ∃ u' ∈ IntegralBlockLevi D w k, x = u * d * u') ∧
    ∀ y, (∃ u ∈ IntegralBlockLevi D w k, ∃ u' ∈ IntegralBlockLevi D w k, y = u * d * u') → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ IntegralBlockLevi D w k
def LeviSphericalHeckeCommutative : Prop := ∀ (B : Base) (D : Datum B) (w : RamanujanSelberg.Pl D.K) (k : ℕ) (d d' g : GL (Fin D.N) (w.adicCompletion D.K))
  (Rs Rs' : Finset (GL (Fin D.N) (w.adicCompletion D.K))),
  (∀ M ∈ [d.val, d'.val, g.val], ∀ i j : Fin D.N, (i.val < k ↔ ¬ j.val < k) → M i j = 0) →
  IsLeviDoubleCosetRepresentatives D w k d Rs → IsLeviDoubleCosetRepresentatives D w k d' Rs' →
  ((Rs ×ˢ Rs').filter fun q => q.2⁻¹ * q.1⁻¹ * g ∈ IntegralBlockLevi D w k).card = ((Rs' ×ˢ Rs).filter fun q => q.2⁻¹ * q.1⁻¹ * g ∈ IntegralBlockLevi D w k).card
end ArtinGalois.Fam
