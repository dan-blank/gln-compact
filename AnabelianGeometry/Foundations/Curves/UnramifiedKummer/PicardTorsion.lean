import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.Degree

noncomputable section

namespace PadicSections
namespace G
namespace PicardTorsionCardinality

open B

variable (K F : Type) [Field K] [Field F] [Algebra K F]

def uS (l : ℕ) : Subgroup Fˣ where
  carrier := {f | ∃ D : HDiv K F, IsDivOf K F (f : F) D ∧ ∀ V, (l : ℤ) ∣ D V}
  one_mem' := ⟨0, fun V t _ => by simp, fun V => by simp⟩
  mul_mem' := by
    rintro f g ⟨D, hD, hDl⟩ ⟨E, hE, hEl⟩
    refine ⟨D + E, fun V t ht => ?_, fun V => by
      rw [Finsupp.add_apply]; exact dvd_add (hDl V) (hEl V)⟩
    rw [Units.val_mul, map_mul, hD V t ht, hE V t ht, Finsupp.add_apply,
      zpow_add₀ (Voc_unif_ne_zero V ht)]
  inv_mem' := by
    rintro f ⟨D, hD, hDl⟩
    refine ⟨-D, fun V t ht => ?_, fun V => by
      rw [Finsupp.neg_apply]; exact (dvd_neg).2 (hDl V)⟩
    rw [Units.val_inv_eq_inv_val, map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]

variable {K F}

theorem zpow_inj_of_lt {G : Type} [LinearOrderedCommGroupWithZero G] {a : G} (h0 : a ≠ 0)
    (h1 : a < 1) {m n : ℤ} (h : a ^ m = a ^ n) : m = n := by
  have hmn : a ^ (m - n) = 1 := by rw [zpow_sub₀ h0, h, div_self (zpow_ne_zero _ h0)]
  by_contra hne
  have hne' : m - n ≠ 0 := sub_ne_zero.mpr hne
  rcases Int.eq_nat_or_neg (m - n) with ⟨j, hj | hj⟩
  · have hj0 : j ≠ 0 := by rintro rfl; simp at hj; exact hne' hj
    rw [hj, zpow_natCast] at hmn
    exact absurd hmn (ne_of_lt (pow_lt_one₀ zero_le h1 hj0))
  · have hj0 : j ≠ 0 := by rintro rfl; simp at hj; exact hne' hj
    rw [hj, zpow_neg, zpow_natCast, inv_eq_one] at hmn
    exact absurd hmn (ne_of_lt (pow_lt_one₀ zero_le h1 hj0))

theorem div_uniq (hu : ∀ V : HPlace K F, ∃ t : F, IsUnif V t) {f : F} {D D' : HDiv K F}
    (hD : IsDivOf K F f D) (hD' : IsDivOf K F f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  have h := (hD V t ht).symm.trans (hD' V t ht)
  exact zpow_inj_of_lt (Voc_unif_ne_zero V ht) ht.1 h

theorem nsmul_inj {l : ℕ} (hl : 0 < l) {D D' : HDiv K F} (h : l • D = l • D') : D = D' := by
  ext V
  have := congrArg (fun X : HDiv K F => X V) h
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast hl.ne') this

variable (K F) in
def dv {l : ℕ} (f : uS K F l) : HDiv K F := Classical.choose f.2

theorem isDivOf_and_dvd_chosenDivisor {l : ℕ} (f : uS K F l) : IsDivOf K F ((f : Fˣ) : F) (dv K F f) ∧ ∀ V, (l : ℤ) ∣ dv K F f V :=
  Classical.choose_spec f.2

variable (K F) in
def dq {l : ℕ} (f : uS K F l) : HDiv K F := Finsupp.mapRange (fun n : ℤ => n / l) (by simp) (dv K F f)

theorem nsmul_dividedDivisor {l : ℕ} (f : uS K F l) : l • dq K F f = dv K F f := by
  ext V
  simp only [dq, Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
  exact Int.mul_ediv_cancel' ((isDivOf_and_dvd_chosenDivisor f).2 V)

theorem isDivOf_smul_dq {l : ℕ} (f : uS K F l) : IsDivOf K F ((f : Fˣ) : F) (l • dq K F f) := by
  rw [nsmul_dividedDivisor]; exact (isDivOf_and_dvd_chosenDivisor f).1


theorem isDivOf_mul {f g : F} {D E : HDiv K F} (hD : IsDivOf K F f D) (hE : IsDivOf K F g E) :
    IsDivOf K F (f * g) (D + E) := by
  intro V t ht
  rw [map_mul, hD V t ht, hE V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

section Hom

variable (hu : ∀ V : HPlace K F, ∃ t : F, IsUnif V t) (hdeg : ∀ D ∈ Prin K F, D.deg = 0)
  {l : ℕ} (hl : 0 < l)
include hu hl

theorem dividedDivisor_mul (f g : uS K F l) : dq K F (f * g) = dq K F f + dq K F g := by
  apply nsmul_inj hl
  rw [smul_add]
  apply div_uniq hu (isDivOf_smul_dq (f * g))
  have := isDivOf_mul (isDivOf_smul_dq f) (isDivOf_smul_dq g)
  simpa only [Subgroup.coe_mul, Units.val_mul] using this

omit hu in
include hdeg in
theorem dq_mem_div0 (f : uS K F l) : dq K F f ∈ DegreeZeroDivisors K F := by
  have hP : l • dq K F f ∈ Prin K F := ⟨_, (f : Fˣ).ne_zero, isDivOf_smul_dq f⟩
  have h := hdeg _ hP
  show degHom K F (dq K F f) = 0
  have h2 : degHom K F (l • dq K F f) = 0 := h
  rw [map_nsmul, nsmul_eq_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hl.ne')

omit hu in
include hdeg in
theorem mk_dq_mem_pic0Tors (f : uS K F l) :
    (QuotientAddGroup.mk (⟨dq K F f, dq_mem_div0 hdeg hl f⟩ : DegreeZeroDivisors K F) : PicardZero K F) ∈ Pic0Tors K F l := by
  show l • (QuotientAddGroup.mk (⟨dq K F f, dq_mem_div0 hdeg hl f⟩ : DegreeZeroDivisors K F) : PicardZero K F) = 0
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  exact ⟨_, (f : Fˣ).ne_zero, isDivOf_smul_dq f⟩

include hdeg in
def psi : uS K F l →* Multiplicative (Pic0Tors K F l) :=
  MonoidHom.mk' (fun f => Multiplicative.ofAdd
    ⟨QuotientAddGroup.mk (⟨dq K F f, dq_mem_div0 hdeg hl f⟩ : DegreeZeroDivisors K F), mk_dq_mem_pic0Tors hdeg hl f⟩)
    (fun f g => by
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      simp only [toAdd_ofAdd, toAdd_mul, AddSubgroup.coe_add]
      rw [← QuotientAddGroup.mk_add]
      congr 1
      exact Subtype.ext (dividedDivisor_mul hu hl f g))

end Hom


end PicardTorsionCardinality
end G
end PadicSections

end
