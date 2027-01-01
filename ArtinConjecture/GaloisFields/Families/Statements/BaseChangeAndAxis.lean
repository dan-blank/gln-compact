import Mathlib
import ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import ForMathlib.Compatibility.Lemmas
import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base} {D : Datum B} {c : Coef B}

def EOv {A A' : Fld} [NumberField A] [NumberField A'] (h : A ≤ A') {v : RamanujanSelberg.Pl A} {v' : RamanujanSelberg.Pl A'}
    (e : LocalCorrespondence.Ext (lf v) (lf v')) : Prop := letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra; e.Over
structure DatumLiesOver (D D' : Datum B) where
  hF : D.F ≤ D'.F
  reach : Reach D.K D'.K
  hP : ∀ v', v' ∈ D'.P ↔ ∃ v ∈ D.P, PlaceLiesAbove v' v
  ρ : Fin D'.r → Fin D.r
  hR : ∀ᶠ n in NatHyperfilter₂, (∀ i', PlaceLiesAbove (D'.q i' n) (D.q (ρ i') n) ∧ PlaceLiesAbove (D'.qt i' n) (D.qt (ρ i') n)) ∧
    (∀ i v', PlaceLiesAbove v' (D.q i n) → ∃ i', ρ i' = i ∧ v' = D'.q i' n) ∧
    (∀ i P, Lies P (D.q i n) → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D'.F) ∧
    (∀ i' (e : LocalCorrespondence.Ext (lf (D.q (ρ i') n)) (lf (D'.q i' n))), EOv hF e → e.f (D.unif (ρ i') n) = D'.unif i' n) ∧
    ∀ i' (y : 𝓞 D.F) (y' : 𝓞 D'.F) (t : (𝓞 D.F ⧸ (D.q (ρ i') n).asIdeal)ˣ) (t' : (𝓞 D'.F ⧸ (D'.q i' n).asIdeal)ˣ),
      ((y' : D'.F) : Qb) = ((y : D.F) : Qb) → (t : 𝓞 D.F ⧸ (D.q (ρ i') n).asIdeal) = Ideal.Quotient.mk _ y →
      (t' : 𝓞 D'.F ⧸ (D'.q i' n).asIdeal) = Ideal.Quotient.mk _ y' → D'.lg i' n t' = D.lg (ρ i') n t
  ν : WeightGroup D' × Dg D' →* WeightGroup D × Dg D
  cont : Continuous ν
  νW : ∀ (v' : D'.P) (v : D.P) (e : LocalCorrespondence.Ext (lf v.1) (lf v'.1)), EOv hF e →
    ∀ (x' : (v'.1.adicCompletionIntegers D'.F)ˣ) (x : (v.1.adicCompletionIntegers D.F)ˣ),
      e.nm ((x' : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F) = (x : v.1.adicCompletionIntegers D.F) →
      ν (QuotientGroup.mk (atv v' x'), 1) = (QuotientGroup.mk (atv v x), 1)
  νD : ∀ z : Fin D'.r → ℤ_[B.p],
    ν (1, Multiplicative.ofAdd z) = (1, Multiplicative.ofAdd fun i => ∑ i' with ρ i' = i, z i')

abbrev Germ (D : Datum B) (c : Coef B) : Type := MvPowerSeries (Fin D.r) c.Ep
def Datum.S0p (D : Datum B) : Prop := ∀ v, v ∈ D.S0 ↔ (B.p : 𝓞 D.F) ∈ v.asIdeal
def Seed (A : F0 D) (c : Coef B) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) : Prop := D.SatisfiesStandingConditions ∧ D.S0p ∧ A.ValIn c ∧ A.IsPi 1 φ0

end ArtinGalois.Fam
