import ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.SplitPlaces
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.NumberFields.Towers.CMFields
import Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.CoefficientContinuity
set_option autoImplicit false
open scoped Classical Pointwise NumberField
open NumberField DworkFamily.St ArtinGalois.Data

namespace ArtinGaloisProofs.B3low
open ArtinGaloisProofs.InducedHodgeTateWeightStep (trans_F gal_iff gal_sup mem_gal_sqrtField_iff₃ sq_sq cc_inv cc_pos cc_neg)

section resid
variable {K : Fld} [NumberField K]

instance intZb : Algebra.IsIntegral (𝓞 K) Zb :=
  ⟨fun x => (NumberField.RingOfIntegers.isIntegral (K := Qb) x).tower_top⟩

theorem under_max {P : Ideal Zb} (hP : P.IsMaximal) : (P.under (𝓞 K)).IsMaximal :=
  CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P

theorem under_facts {P : Ideal Zb} (hP : P.IsMaximal) :
    Finite (𝓞 K ⧸ P.under (𝓞 K)) ∧ 1 < qN K P := by
  have hm := under_max (K := K) hP
  have hne : P.under (𝓞 K) ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField K)
  have hc : qN K P = Ideal.absNorm (P.under (𝓞 K)) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  have h0 : Ideal.absNorm (P.under (𝓞 K)) ≠ 0 := fun h => hne (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm (P.under (𝓞 K)) ≠ 1 := fun h => hm.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  refine ⟨Nat.finite_of_card_ne_zero (by rw [← qN, hc]; exact h0), by rw [hc]; omega⟩

end resid

theorem bot_le_fld (k : Fld) : (⊥ : Fld) ≤ k := bot_le

theorem frob_bot {k : Fld} [NumberField k] [NumberField (⊥ : Fld)] {P : Ideal Zb} (hP : P.IsMaximal) {φ : AbsGaloisRat}
    (hφ : IsFrob (⊥ : Fld) P φ) (hk : φ ∈ Gal k) :
    IsFrob k P φ ∧ ∀ x : 𝓞 k, ∃ z : 𝓞 (⊥ : Fld), algebraMap (𝓞 k) Zb x - algebraMap (𝓞 (⊥ : Fld)) Zb z ∈ P := by
  obtain ⟨hfb, hq0⟩ := under_facts (K := (⊥ : Fld)) hP
  obtain ⟨hfk, -⟩ := under_facts (K := k) hP
  have hle : qN k P ≤ qN (⊥ : Fld) P := PolarisedDeformation.ke.qq_le_of_smul_sub_pow_mem hk hφ.2 hq0
  let ι : 𝓞 (⊥ : Fld) →+* 𝓞 k := RingOfIntegers.mapRingHom (IntermediateField.inclusion (bot_le_fld k)).toRingHom
  have hι : ∀ z, algebraMap (𝓞 k) Zb (ι z) = algebraMap (𝓞 (⊥ : Fld)) Zb z := fun z => RingOfIntegers.ext rfl
  have hcomap : (P.under (𝓞 k)).comap ι = P.under (𝓞 (⊥ : Fld)) := by
    ext z; simp only [Ideal.under_def, Ideal.mem_comap, hι]
  let qm := Ideal.quotientMap (P.under (𝓞 k)) ι le_rfl
  have hinj : Function.Injective qm := Ideal.quotientMap_injective
  have hcard : Nat.card (𝓞 (⊥ : Fld) ⧸ (P.under (𝓞 k)).comap ι) = qN (⊥ : Fld) P := by
    rw [hcomap]; rfl
  have hbij := hinj.bijective_of_nat_card_le (by rw [hcard]; exact hle)
  have heq : qN k P = qN (⊥ : Fld) P := by
    have := Nat.card_congr (Equiv.ofBijective qm hbij)
    rw [hcard] at this; exact this.symm
  refine ⟨⟨hk, fun x => by rw [heq]; exact hφ.2 x⟩, fun x => ?_⟩
  obtain ⟨z', hz'⟩ := hbij.2 (Ideal.Quotient.mk _ x)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z'
  refine ⟨z, ?_⟩
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hz'
  have := hz'
  rw [Ideal.under_def, Ideal.mem_comap, map_sub, hι] at this
  rw [← neg_sub, neg_mem_iff]
  exact this

theorem exists_place_under_of_isMaximal (K : Fld) [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) :
    ∃ w : RamanujanSelberg.Pl K, w.asIdeal = P.under (𝓞 K) := by
  have hm := under_max (K := K) hP
  exact ⟨⟨P.under (𝓞 K), hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField K)⟩, rfl⟩

theorem ultra_lt {p : ℕ} [Fact p.Prime] {a b : Ql p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)

theorem ultra_le {p : ℕ} [Fact p.Prime] {a b : Ql p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  le_trans (IsUltrametricDist.norm_add_le_max a b) (max_le ha hb)

end ArtinGaloisProofs.B3low
