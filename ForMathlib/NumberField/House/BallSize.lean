import ForMathlib.Elimination.Arithmetic.HeightBound
import ForMathlib.Elimination.Polynomial.Ball
import ForMathlib.NumberField.Approximation.IntegralScaling
import ForMathlib.NumberField.House.Ball
import ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial NumberField Real Size IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] {g : ℕ} {B : ℝ}

namespace Subring

variable {R : Subring (𝓞 F)}

theorem house_le_of_mem_logHouseBall {c : 𝓞 F} (hc : c ∈ R.logHouseBall B) :
    house (c : F) ≤ exp B :=
  (WittVanishing.house_le_exp_logHouse c).trans (exp_le_exp.2 hc.2)

theorem logHouseBall_logHouseBall_subset (hB : 0 ≤ B) :
    Size.smallPolyValues g (R.logHouseBall B) ⊆ R.logHouseBall (g * (B + 1)) := by
  refine fun a ha ↦ ⟨smallPolyValues_subset_subring (Set.sep_subset _ _) ha,
    (WittVanishing.logHouse_le_iff (by positivity)).2 fun v ↦ ?_⟩
  have le : (R.logHouseBall B).MapsTo (algebraMap (𝓞 F) F) {x | v x ≤ exp B} :=
    fun _ hc ↦ (WittVanishing.logHouse_le_iff hB).1 hc.2 v
  calc v a ≤ (2 * exp B) ^ g :=
        absoluteValue_le_of_mem_smallPolyValues v.1 (one_le_exp hB) (fun _ ↦ id)
          (map_mem_smallPolyValues (algebraMap (𝓞 F) F) le ha)
    _ ≤ exp (g * (B + 1)) := by grw [exp_nat_mul, exp_add, mul_comm, exp_one_gt_two]

end Subring

namespace Size

open WittVanishing

variable {σ α : Type*} {Λ : ℝ}

variable (F) in
abbrev houseBall (Λ : ℝ) : Set (𝓞 F) := (⊤ : Subring (𝓞 F)).logHouseBall Λ

theorem abs_le_of_mem_houseBall {y : 𝓞 F} (hy : y ∈ houseBall F Λ) (w : Place F) :
    w.abs (y : F) ≤ exp (w.arch * Λ) := by
  grw [w.abs_le_house_pow y.isIntegral_coe, exp_nat_mul, ← hy.2]
  exact pow_le_pow_left₀ (house_nonneg _) (house_le_exp_logHouse y) _

theorem affineLogHeight_aeval_le_of_mem_smallPolysOver [Finite σ] [Finite α] {R : Subring (𝓞 F)}
    (hΛ : 0 ≤ Λ) {P : α → MvPolynomial σ (𝓞 F)}
    (hP : ∀ l, P l ∈ smallPolysOver g (R.logHouseBall Λ) σ) (x : σ → F) :
    affineLogHeight (fun l ↦ aeval x (P l)) ≤ g * (affineLogHeight x + (Λ + 1)) := by
  have local_le (w : Place F) (M : ℝ) (hM : 1 ≤ M) (x_le : ∀ i, w.abs (x i) ≤ M) (l : α) :
      w.abs (aeval x (P l)) ≤ exp (g * (Λ + 1)) ^ w.arch * M ^ g := by
    let C := exp (w.arch * Λ)
    have hC : 1 ≤ C := one_le_exp (by positivity)
    have mem : aeval x (P l) ∈ smallPolyValues g {a | w.abs a ≤ C * M} := by
      refine map_mem_smallPolyValues (aeval x) ?_ (hP l)
      rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
      · grw [← hM]
        simpa using abs_le_of_mem_houseBall ⟨trivial, hc.2⟩ w
      · grw [← hC]
        simpa using x_le i
    calc _ ≤ (2 ^ w.arch * (C * M)) ^ g :=
          abs_le_of_mem_smallPolyValues w (one_le_mul_of_one_le_of_one_le hC hM) (fun _ ↦ id) mem
      _ = ((exp Λ * 2) ^ g) ^ w.arch * M ^ g := by
          simp only [C, exp_nat_mul]
          ring
      _ ≤ _ := by grw [exp_nat_mul, exp_add, exp_one_gt_two]
  grw [affineLogHeight_le_of_forall_place (exp_nonneg _) g local_le,
    posLog_eq_log (by simpa using by positivity), log_exp, ← mul_add]

end Size
