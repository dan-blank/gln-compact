import GaussianModel.FormsAsCovers.Sheaf.Growth.UniformBound
import GaussianModel.FormsAsCovers.FibrePowers.Volume.Sequence

namespace FormsAsCovers.Rate
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety FormsAsCovers.Sheaf FormsAsCovers.Sheaf.Growth Filter Topology Set
open Powers (IsEven IsNarrow HasGrowth)
open Grand.Toric (seg)

variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} {X : Variety K E d} {δ : ℝ}

variable (X) in
structure IsUniform : Prop where
  even : IsEven X.toPads
  growth (n : ℕ) (δ : ℝ) : 0 < δ → ∃ e C, ∀ a : ℚ, 0 < a → HasGrowth X.toPads ((a : ℝ) • X.H) n δ e C

theorem exists_narrow' (pos : 0 < δ) : ∃ θ > 0, θ ≤ δ ∧ ∀ {K : Type} [OpField K] {X : Variety K E d}, IsEven X.toPads → ∀ Q N, IsPolytope Q → Ring.Absorbs X Q → N.Finite →
    IsNarrow X.toPads Q θ N → Narrow X.toPads (Q + Q) δ N := by
  obtain ⟨m, small⟩ := exists_nat_one_div_lt (div_pos pos three_pos)
  obtain ⟨θ, θ0, lt⟩ := exists_pos_mul_lt (div_pos pos three_pos) (m + 1 + 1)
  refine ⟨θ / 2, half_pos θ0, by nlinarith [mul_nonneg m.cast_nonneg θ0.le], fun {K} _ X even Q N p ab f h => ?_⟩
  have v := ab.vol_pos
  have e : ∀ᶠ i in late, ∃ (σ y : X.F) (g : 𝔖), IsUnit σ ∧ ‖y‖ ≤ δ ∧ ∀ s ∈ N, ev s * od σ ∈ Submodule.span Kᵐᵒᵖ ((g • ·) '' X.pad (Q + Q) i) ⊔ ideal K y := by
    filter_upwards [h, (even Q p _ v).eventually_const_le (u := 1 - δ / 3) (by simpa [v.ne'])] with i e big
    obtain ⟨σ, -, unit, g, y, n, k⟩ := exists_unit_denominator (K := K) f (X.finite_pad Q i) (X.finite_pad (Q + Q) i) (mul_pos (Nat.cast_pos.2 (X.κ_pos i)) v)
      (e.trans_lt (half_lt_self θ0)) m.succ_pos
    exact ⟨σ, y, g, unit, by simp only [one_div, Nat.cast_succ] at n small; linarith, k⟩
  obtain ⟨σ, e⟩ := e.choice
  obtain ⟨y, e⟩ := e.choice
  obtain ⟨g, k⟩ := e.choice
  refine ⟨.mk late σ, .mk late y, isUnit_iff_rank.2 (tendsto_nhds_unique_of_eventuallyEq (UltraPower.tendsto_rank late σ) tendsto_const_nhds
    (k.mono fun _ k => isUnit_iff_rank.1 k.1)), le_of_tendsto (UltraPower.tendsto_rank late y) (k.mono fun _ k => k.2.1), fun s m => ?_⟩
  obtain ⟨β, k⟩ := (k.mono fun _ k => Submodule.mem_sup.1 (k.2.2 s m)).choice
  obtain ⟨c, e⟩ := Eventually.choice (r := fun i c => ev s * od (σ i) - β i = y i * c) (k.mono fun _ ⟨_, _, ⟨c, d⟩, e⟩ => ⟨c, by simp [← e, d]⟩)
  refine ⟨.mk late β, X.mk_mem fun U u => mem_map.2 ?_, .mk late c, ?_⟩
  · filter_upwards [(X.tendsto_pad _).eventually (X.eventually_span u), k] with i a b
    exact a (g i)⁻¹ _ (by simp) (by simpa [image_image] using copy_mem_span (g i)⁻¹ b.1)
  · change ev (UltraPower.mk late fun _ => s) * _ - _ = _
    simp only [ev_mk, oddEmbedding_mk, ← map_mul, ← map_sub]
    exact UltraPower.mk_congr _ e

end FormsAsCovers.Rate
