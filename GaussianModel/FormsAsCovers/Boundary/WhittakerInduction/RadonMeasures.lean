import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.Defs
import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.DistributionValuedMeasure
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Convex.Cone.Extension

noncomputable section
namespace FormsAsCovers.Boundary
open Filter Topology Set MeasureTheory

namespace Values
variable {E : Type*} [Values E] {x y : E} {r : ℝ}

theorem abs_smul_le (r : ℝ) (x : E) : |r • x| ≤ |r| • |x| := by
  have (r : ℝ) : r • x ≤ |r| • |x| := by
    obtain e | e := abs_choice r
    · simpa [e] using smul_le_smul_of_nonneg_left (le_abs_self x) (abs_nonneg r)
    · simpa [e] using smul_le_smul_of_nonneg_left (neg_le_abs x) (abs_nonneg r)
  exact abs_le'.2 ⟨this r, by simpa using this (-r)⟩

theorem eq_zero (h : ∀ ε : ℝ, 0 < ε → |x| ≤ ε • y) : x = 0 :=
  have ⟨a, b⟩ := abs_le'.1 (archimedean h); a.antisymm (neg_nonpos.1 b)

end Values

variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup V] {K K' Ω : Set Y} {w w' : Y → V}

namespace IsWeight

theorem eq_zero (h : IsWeight K w) {y} (m : y ∉ K) : w y = 0 := not_not.1 (mt h.mem m)

theorem mono (h : IsWeight K w) (l : K ⊆ K') : IsWeight K' w := ⟨h.1, (l <| h.mem ·)⟩

theorem of_zero (c : Continuous w) (h : ∀ y ∉ K, w y = 0) : IsWeight K w := ⟨c, not_imp_comm.1 (h _)⟩

theorem sub (h : IsWeight K w) (k : IsWeight K w') : IsWeight K (w - w') := of_zero (h.1.sub k.1) fun _ m => by simp [h.eq_zero m, k.eq_zero m]

theorem sum {I : Type} [Fintype I] {w : I → Y → V} (h : ∀ i, IsWeight K (w i)) : IsWeight K (∑ i, w i) :=
  of_zero (Finset.sum_fn _ w ▸ continuous_finsetSum _ fun i _ => (h i).1) fun _ m => by simp [(h _).eq_zero m]

theorem smul {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 V] {f : Y → 𝕜} (h : IsWeight K w) (c : Continuous f) : IsWeight K fun y => f y • w y :=
  ⟨c.smul h.1, (h.mem <| right_ne_zero_of_smul ·)⟩

theorem re {w : Y → ℂ} (h : IsWeight K w) : IsWeight K fun y => (w y).re := of_zero (Complex.continuous_re.comp h.1) fun _ m => by simp [h.eq_zero m]

theorem abs_le {E : Type*} [Values E] {L : (Y → ℝ) →ₗ[ℝ] E} {C : E} {w : Y → ℝ} {B : ℝ} (h : IsWeight K w)
    (b : ∀ w, IsWeight K w → (∀ y, |w y| ≤ 1) → |L w| ≤ C) (p : 0 ≤ B) (le : ∀ y, |w y| ≤ B) : |L w| ≤ B • C := by
  obtain rfl | p := p.eq_or_lt
  · simp [show w = 0 from funext fun y => abs_nonpos_iff.1 (le y)]
  grw [← smul_inv_smul₀ p.ne' w, map_smul, Values.abs_smul_le, b (B⁻¹ • w) (h.smul (f := fun _ => B⁻¹) continuous_const), abs_of_pos p]
  exact fun y => by simpa [abs_of_pos p, inv_mul_le_one₀ p] using le y

end IsWeight

def IsRadon (Ω : Set Y) (L : (Y → ℝ) →ₗ[ℝ] ℝ) : Prop := ∀ K ⊆ Ω, IsCompact K → ∃ C, ∀ w, IsWeight K w → (∀ y, |w y| ≤ 1) → |L w| ≤ C

namespace IsRadon
variable {L : (Y → ℝ) →ₗ[ℝ] ℝ} (h : IsRadon Ω L)
include h

theorem exists_dual (s : K ⊆ Ω) [CompactSpace K] : ∃ L' : C(K, ℝ) →L[ℝ] ℝ, ∀ w (f : C(K, ℝ)), IsWeight K w → (∀ y, f y = w y) → L' f = L w := by
  obtain ⟨C, b⟩ := h K s (isCompact_iff_compactSpace.2 ‹_›)
  let W : Submodule ℝ (Y → ℝ) := ⟨⟨⟨{w | IsWeight K w}, fun a b => .of_zero (a.1.add b.1) fun _ m => by simp [a.eq_zero m, b.eq_zero m]⟩,
    .of_zero continuous_const (by simp)⟩, fun c _ a => IsWeight.smul (f := fun _ => c) a continuous_const⟩
  let e : W →ₗ[ℝ] C(K, ℝ) := ⟨⟨fun w => ⟨fun y => w.1 y, w.2.1.comp continuous_subtype_val⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨L', eq, -⟩ := exists_extension_norm_eq _ ((L ∘ₗ W.subtype).compLeftInverse e)
  refine ⟨L', fun w f a k => ?_⟩
  have k : e ⟨w, a⟩ = f := (ContinuousMap.ext k).symm
  refine (eq ⟨f, _, k⟩).trans (LinearMap.compLeftInverse_apply_of_bdd _ _ ⟨C, fun w => ?_⟩ _ _ k)
  refine (w.2.abs_le b (norm_nonneg (e w)) fun y => ?_).trans_eq (mul_comm ..)
  by_cases m : y ∈ K
  exacts [(e w).norm_coe_le_norm ⟨y, m⟩, by simp [w.2.eq_zero m]]

variable {J : X → Y → ℝ} (j : Continuous J.uncurry) (k : ∀ R, IsCompact R → ∃ K ⊆ Ω, IsCompact K ∧ ∀ x ∈ R, ∀ y, J x y ≠ 0 → y ∈ K)
include j k

theorem integral [MeasureSpace X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)] {f : X → ℝ} (cf : Continuous f)
    (r : HasCompactSupport f) (ci : Continuous fun y => ∫ x, J x y * f x) : L (fun y => ∫ x, J x y * f x) = ∫ x, L (J x) * f x := by
  obtain ⟨K, s, c, z⟩ := k _ r
  have := isCompact_iff_compactSpace.1 c
  obtain ⟨L', e⟩ := h.exists_dual s
  let F : C(X × K, ℝ) := ⟨fun p => J p.1 p.2, j.comp (continuous_id.prodMap continuous_subtype_val)⟩
  have i : Integrable fun x => f x • F.curry x := (cf.smul F.curry.continuous).integrable_of_hasCompactSupport r.smul_right
  have w (x) : IsWeight K (f x • J x) := ⟨(j.uncurry_left x).const_smul _, fun n => z x (subset_tsupport _ (left_ne_zero_of_mul n)) _ (right_ne_zero_of_mul n)⟩
  rw [← e _ (∫ x, f x • F.curry x) (.of_zero ci fun y m => integral_eq_zero_of_ae (.of_forall fun x => (mul_comm ..).trans ((w x).eq_zero m)))
    fun y => (ContinuousMap.integral_apply i y).trans (integral_congr_ae (.of_forall fun _ => mul_comm _ _)), ← L'.integral_comp_comm i]
  congr with x
  rw [e _ _ (w x) fun _ => rfl, map_smul, smul_eq_mul, mul_comm]

end IsRadon
end FormsAsCovers.Boundary
