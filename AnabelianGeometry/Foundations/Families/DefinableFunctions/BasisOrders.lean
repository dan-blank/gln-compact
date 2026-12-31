import Mathlib
import AnabelianGeometry.Foundations.Families.DefinableFunctions.ClosureProperties
import AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import AnabelianGeometry.Foundations.Curves.FunctionDegree.DivisorDegree
import AnabelianGeometry.Foundations.Curves.FunctionDegree.ProductInverse
import AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.DegreeOnePlace

noncomputable section

namespace PadicSections
namespace G
namespace DefinableFunctionsPart1

open B HR UltralimitFunctionField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem ordIs_iff {V : HPlace K F} {t : F} (ht : IsUnif V t) (Y : F) (e : ℤ) :
    OrdIs V Y e ↔ V.1.valuation Y = V.1.valuation t ^ e := by
  constructor
  · rintro ⟨t', h1, h2, h3⟩
    rw [h3, valuation_eq_of_isUnif₉ ⟨h1, h2⟩ ht]
  · intro h; exact ⟨t, ht.1, ht.2, h⟩

theorem ordIs_unif {V : HPlace K F} {Y : F} {e : ℤ} (h : OrdIs V Y e) :
    ∃ t, IsUnif V t ∧ V.1.valuation Y = V.1.valuation t ^ e := by
  obtain ⟨t, h1, h2, h3⟩ := h; exact ⟨t, ⟨h1, h2⟩, h3⟩

theorem zpow_inj {V : HPlace K F} {t : F} (ht : IsUnif V t) {a b : ℤ}
    (h : V.1.valuation t ^ a = V.1.valuation t ^ b) : a = b :=
  (zpow_right_strictAnti₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1).injective h

theorem zpow_lt_iff {V : HPlace K F} {t : F} (ht : IsUnif V t) {a b : ℤ} :
    V.1.valuation t ^ a < V.1.valuation t ^ b ↔ b < a := by
  have hsa := zpow_right_strictAnti₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1
  exact ⟨fun h => lt_of_not_ge (fun hc => absurd h (not_lt.2 (hsa.antitone hc))), fun h => hsa h⟩

theorem zpow_le_iff {V : HPlace K F} {t : F} (ht : IsUnif V t) {a b : ℤ} :
    V.1.valuation t ^ a ≤ V.1.valuation t ^ b ↔ b ≤ a := by
  have hsa := zpow_right_strictAnti₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1
  exact ⟨fun h => le_of_not_gt (fun hc => absurd (hsa hc) (not_lt.2 h)), fun h => hsa.antitone h⟩

theorem ordIs_unique {V : HPlace K F} {Y : F} {e e' : ℤ} (h : OrdIs V Y e) (h' : OrdIs V Y e') :
    e = e' := by
  obtain ⟨t, ht, h1⟩ := ordIs_unif h
  rw [ordIs_iff ht] at h'
  exact zpow_inj ht (h1.symm.trans h')

theorem ordIs_ne_zero {V : HPlace K F} {Y : F} {e : ℤ} (h : OrdIs V Y e) : Y ≠ 0 := by
  obtain ⟨t, ht, h1⟩ := ordIs_unif h
  rintro rfl
  rw [map_zero] at h1
  exact zpow_ne_zero e (B.Voc_unif_ne_zero V ht) h1.symm

theorem ordIs_of_div {V : HPlace K F} (hu : ∃ t, IsUnif V t) {Y : F} {E : HDiv K F}
    (hE : IsDivOf K F Y E) : OrdIs V Y (E V) := by
  obtain ⟨t, ht⟩ := hu
  exact (ordIs_iff ht Y _).2 (hE V t ht)

theorem val_const (V : HPlace K F) {c : K} (hc : c ≠ 0) : V.1.valuation (algebraMap K F c) = 1 := by
  have h1 : V.1.valuation (algebraMap K F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap K F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have hpos : 0 < V.1.valuation (algebraMap K F c) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem valAt_exists {V : HPlace K F} (hd : V.deg = 1) (y : F) : ∃ a : K, ValAt V y a := by
  by_cases hy : y ∈ V.1
  · obtain ⟨c, hc⟩ := exists_const_valuation_sub_lt_one_of_deg_one V hd y hy
    exact ⟨c, fun _ => hc, fun h => absurd hy h⟩
  · exact ⟨0, fun h => absurd h hy, fun _ => rfl⟩

theorem val_sum_min {V : HPlace K F} {t : F} (ht : IsUnif V t) {M : ℕ} (w : Fin M → F) (d : Fin M → ℤ)
    (hd : Function.Injective d) (hw : ∀ j, V.1.valuation (w j) = V.1.valuation t ^ d j)
    (c : Fin M → K) (j₀ : Fin M) (hj₀ : c j₀ ≠ 0) (hmin : ∀ j, c j ≠ 0 → d j₀ ≤ d j) :
    V.1.valuation (∑ j, c j • w j) = V.1.valuation t ^ d j₀ := by
  classical
  have hv : ∀ j, V.1.valuation (c j • w j) = if c j = 0 then 0 else V.1.valuation t ^ d j := by
    intro j; split_ifs with h
    · simp [h]
    · rw [Algebra.smul_def, map_mul, val_const V h, one_mul, hw j]
  have key : V.1.valuation (∑ j ∈ Finset.univ, c j • w j) = V.1.valuation (c j₀ • w j₀) := by
    apply Valuation.map_sum_eq_of_lt _ (Finset.mem_univ _)
    intro j hj
    have hne : j ≠ j₀ := by simpa using hj
    rw [hv, hv, if_neg hj₀]
    split_ifs with h
    · exact zero_lt_iff.2 (zpow_ne_zero _ (B.Voc_unif_ne_zero V ht))
    · exact (zpow_lt_iff ht).2 (lt_of_le_of_ne (hmin j h) (fun h' => hne (hd h').symm))
  rw [key, hv, if_neg hj₀]

end DefinableFunctionsPart1
end G
end PadicSections
