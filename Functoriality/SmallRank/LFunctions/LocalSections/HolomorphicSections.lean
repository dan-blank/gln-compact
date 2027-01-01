import Functoriality.SmallRank.LFunctions.LocalSections.ZetaIntegralUntwisting
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer.LF
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {Λ : 𝔣.Lam} {b0 : ℝ}

theorem mem_whittakerModel_iff (hΛ : 𝔣.Jac ψ Λ) {z W} :
    W ∈ 𝔣.FamilyWhittakerModel ψ z ↔ ∃ η ∈ 𝔣.InducedFamilySpace z, W = fun a => Λ z (rt a η) := by
  refine ⟨fun h => ?_, fun ⟨η, h, e⟩ => Submodule.subset_span ⟨Λ z, (hΛ.1 z).1, η, h, e⟩⟩
  induction h using Submodule.span_induction with
  | mem W h =>
    obtain ⟨Λ', h', ξ, hξ, rfl⟩ := h
    obtain ⟨c, hc⟩ := (hΛ.1 z).2.2 Λ' h'
    refine ⟨c • ξ, Submodule.smul_mem _ _ hξ, funext fun a => ?_⟩
    rw [hc _ (𝔣.isRightInvariantSpace_inducedFamilySpace z a ξ hξ), rightTranslate_smul, map_smul, smul_eq_mul]
  | zero => exact ⟨0, zero_mem _, funext fun a => by
      rw [(translate_eq_zero_iff (h := a)).2 rfl, map_zero]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, funext fun g => by rw [rightTranslate_add, map_add]; rfl⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨c • a, Submodule.smul_mem _ _ ha, funext fun g => by rw [rightTranslate_smul, map_smul]; rfl⟩
def PP (du : Bool) (P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)) := if du then dualP P else P
theorem δnh_pos (μ : Fin n → ℤ) : 0 < δnh v μ :=
  Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (residueCard_pos₃ v) _
theorem exp_le (μ : Fin n → ℤ) (x : Fin n → ℝ) (h : ∀ i, |x i| ≤ b0) :
    qv v ^ (-∑ i, μ i * x i) ≤ qv v ^ (b0 * ∑ i, |(μ i : ℝ)|) := by
  refine Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le ((neg_le_abs _).trans ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)
end SymplecticTransfer.LF
