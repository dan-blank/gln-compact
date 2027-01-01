import ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP
import Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
set_option autoImplicit false
open scoped Classical NumberField Polynomial
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData Polynomial

namespace ArtinGaloisProofs.B3low

theorem norm_eq_one_of {p : ℕ} [Fact p.Prime] {a b : Ql p} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) : ‖a + b‖ = 1 := by
  apply le_antisymm
  · exact le_trans (IsUltrametricDist.norm_add_le_max a b) (max_le ha.le hb.le)
  · have h := IsUltrametricDist.norm_add_le_max (a + b) (-b)
    rw [add_neg_cancel_right, norm_neg] at h
    rcases le_max_iff.1 h with h | h
    · rw [← ha]; exact h
    · exact absurd (ha ▸ h) (not_le.2 hb)

theorem cong_coeff {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {t a : Multiset ℂ} (ht : Multiset.card t = Multiset.card a)
    (h : ∀ i, ‖ι.symm (t.esymm i - a.esymm i)‖ < 1) (k : ℕ) :
    ‖((((t.map fun z => X - C z).prod).map ι.symm.toRingHom) -
      (((a.map fun z => X - C z).prod).map ι.symm.toRingHom)).coeff k‖ < 1 := by
  rw [coeff_sub, coeff_map, coeff_map]
  by_cases hk : k ≤ Multiset.card t
  · rw [Multiset.prod_X_sub_C_coeff t hk, Multiset.prod_X_sub_C_coeff a (ht ▸ hk), ht, ← map_sub, ← mul_sub,
      map_mul, norm_mul, map_pow, map_neg, map_one, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact h _
  · push Not at hk
    have h1 : ((t.map fun z => X - C z).prod).coeff k = 0 := by
      apply coeff_eq_zero_of_natDegree_lt; rw [natDegree_multiset_prod_X_sub_C_eq_card]; exact hk
    have h2 : ((a.map fun z => X - C z).prod).coeff k = 0 := by
      apply coeff_eq_zero_of_natDegree_lt; rw [natDegree_multiset_prod_X_sub_C_eq_card]; rw [← ht]; exact hk
    rw [h1, h2]; simp

theorem heckePoly_zero {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) :
    RegularReciprocity.St.heckePoly 0 v a = (a.map fun z => X - C z).prod := by
  unfold RegularReciprocity.St.heckePoly; simp

end ArtinGaloisProofs.B3low
