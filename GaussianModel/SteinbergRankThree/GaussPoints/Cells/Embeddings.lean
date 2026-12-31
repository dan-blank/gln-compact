import GaussianModel.SteinbergRankThree.GaussPoints.Cells.Image
import GaussianModel.SteinbergRankThree.GaussPoints.Place.Basic

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ}

theorem Over.carries {L : Lin} [Tensor L] [Complete L] {j : SitedFieldEmbedding K L} (𝓞 : Over 𝓜 j) : Cell.Carries 𝓞.old 𝓜.v 𝓞.v 1 where
  top := 𝓜.field_eq
  top' := 𝓞.field_eq
  const := 𝓞.toMap.const
  bound_eq := 𝓞.ext.bound_eq
  frame := 𝓞.toMap.frame
  onto m := by
    rw [𝓞.frames_eq, 𝓞.toFrames_eq] at m
    obtain ⟨T, m, rfl⟩ := m
    exact ⟨T, 𝓜.frames_eq.ge m, rfl, (one_mul _).symm, by simp [𝓞.pt_eq]⟩

theorem Setting.carries (𝓢 : Setting 𝓜 x) (φ : x.pairs) : Cell.Carries (𝓢.act φ) 𝓢.v 𝓢.v (scaling φ.1) := by
  obtain ⟨g, -, l⟩ := 𝓢.exists_sym φ⁻¹
  have one : (scaling φ.1).scale * (scaling φ⁻¹.1).scale = 1 := by simp [Flow.exp, ← Real.exp_add]
  refine ⟨𝓢.field_eq, 𝓢.field_eq, (𝓢.actMap φ).const, rfl, (𝓢.actMap φ).frame, fun m => ⟨_, g.mem m, (g.sites_eq m).symm, ?_, fun ψ => ?_⟩⟩
  · rw [g.width_eq m, ← mul_assoc, one, one_mul]
  · have : (scaling φ⁻¹.1).app ((scaling φ.1).app ψ) = ψ := by
      ext u
      rw [Scaling.app_apply, Scaling.app_apply, mul_left_comm, ← mul_assoc, one, one_mul]; congr 1
      rw [ContinuousMulEquiv.symm_apply_eq, ContinuousMulEquiv.symm_apply_eq]
      exact Subtype.ext (show u.1 = φ.1.2⁻¹⁻¹ * (φ.1.2⁻¹ * u.1 * φ.1.2⁻¹⁻¹) * φ.1.2⁻¹⁻¹⁻¹ by group)
    conv_lhs => rw [← this, ← l _ m, ← 𝓢.act.mul_apply, inv_mul_cancel, 𝓢.act.one_apply]

end SteinbergRankThree.Gauss
