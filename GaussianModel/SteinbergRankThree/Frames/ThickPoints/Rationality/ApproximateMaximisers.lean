import GaussianModel.SteinbergRankThree.Frames.JetShadows.ConstantMaps

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Finite ι]

namespace Surface.Var
variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {E : Profile G} {A Z : Ω.Sub ι} {ε δ σ τ : ℝ}
  (e : S.IsCell E) (a : v.field A)

noncomputable def shortfall (E : Profile G) (τ : ℝ) (A Z : Ω.Sub ι) : ℝ :=
  τ * rk (v.shade E τ A) - v.acts E (v.shade E τ A) A - (τ * rk Z - v.acts E Z A)

include e a

theorem le_shortfall (σ τ Z) : (τ - σ) * exc (v.shade E σ A) Z ≤ v.shortfall E τ A Z ∧ (σ - τ) * exc Z (v.shade E σ A) ≤ v.shortfall E τ A Z := by
  have m := v.shade_max e a σ
  generalize v.shade E σ A = X at m
  have k := v.acts_sup_add_inf e a a X Z
  rw [sup_idem, inf_idem] at k
  have r := rk_sup_add_inf X Z
  simp only [shortfall, exc, sup_comm Z]
  constructor
  · linear_combination k + m (X ⊓ Z) + v.shade_max e a τ (X ⊔ Z) - σ * r
  · linear_combination k + m (X ⊔ Z) + v.shade_max e a τ (X ⊓ Z) - τ * r

theorem eventually_dist_shade (τ) (p : 0 < ε) : ∀ᶠ σ in 𝓝[>] τ, ∀ Z, v.shortfall E σ A Z ≤ (σ - τ) * ε → dist Z (v.shade E τ A) ≤ 3 * ε := by
  have c : Tendsto (fun σ => 2 * σ - τ) (𝓝[>] τ) (𝓝[≥] τ) := tendsto_nhdsWithin_iff.2
    ⟨(Continuous.tendsto' (by fun_prop) _ _ (by ring)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun σ (l : τ < σ) => show τ ≤ _ by linarith⟩
  filter_upwards [self_mem_nhdsWithin, c.eventually (Metric.tendsto_nhds.1 (v.tendsto_shade e a τ) ε p)] with σ (l : τ < σ) d Z z
  have lo := le_of_mul_le_mul_left ((v.le_shortfall e a τ σ Z).1.trans z) (sub_pos.2 l)
  have hi : exc Z (v.shade E (2 * σ - τ) A) ≤ ε := le_of_mul_le_mul_left (by linarith [(v.le_shortfall e a (2 * σ - τ) σ Z).2]) (sub_pos.2 l)
  rw [dist_eq_excess_add_excess] at d ⊢
  linarith [excess_triangle₄ Z (v.shade E (2 * σ - τ) A) (v.shade E τ A), exc_nonneg (v.shade E τ A) (v.shade E (2 * σ - τ) A)]

end Surface.Var
end SteinbergRankThree
