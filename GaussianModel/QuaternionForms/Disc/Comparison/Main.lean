import GaussianModel.QuaternionForms.Disc.Comparison.Forward
import GaussianModel.QuaternionForms.Disc.Comparison.Converse
import GaussianModel.QuaternionForms.ValuedFieldLimits.Rescaling.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function MeasureTheory

variable {F F' E D : Type} [VField F] [VField F'] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  {S : Scaling F D} {S' : Scaling F' D} {e : Const F →ᵣ 𝒪 E} {x y : Point e} {r : ℝ} {φ : F →ₒ F'}

theorem Scaling.exists_rescale (S : Scaling F D) (h : Scales r φ) (o : Surjective φ) (k : ∀ a, φ a ∈ consts F' ↔ a ∈ consts F) :
    ∃ S' : Scaling F' D, ∀ σ a, S' σ (φ a) = φ (S σ a) := by
  obtain ⟨ψ, i⟩ : ∃ ψ : F' →ₒ F, ∀ a, ψ (φ a) = a := by
    let ψ := RingEquiv.ofBijective φ ⟨φ.injective, o⟩
    have i a : ψ.symm (φ a) = a := ψ.symm_apply_apply a
    exact ⟨⟨ψ.symm, fun g => o.forall.2 fun a => by rw [← map_smul]; simp [-map_smul, i], o.forall.2 (by simp [i])⟩, i⟩
  refine ⟨⟨fun σ => φ.comp ((S σ).comp ψ), ?_, ?_, ?_, ?_, ?_, fun σ e => S.faithful σ fun a => φ.injective (by simpa [i] using e (φ a))⟩, by simp [i]⟩
  all_goals simp +contextual [o.forall, i, k, S.mul_apply, S.const, h.v_map, S.v_apply, mul_left_comm, h.tendstoM_iff, S.continuous]

variable [VComplete F] [VComplete F'] [VComplete E]

theorem Disc.exists_disc_agrees (Δ : Disc S) : ∃ Δ' : DiscComparison.Disc S, Δ'.Agrees Δ :=
  (DiscComparison.exists_matches Δ (κ := .id _) bijective_id (y := .id F) bijective_id one_pos (NHom.depth_id.trans (by simp)) fun _ _ => rfl).imp
    fun _ h => DiscComparison.Disc.Matches.agrees (inv_one (G := ℝ) ▸ h)

theorem DiscComparison.Disc.Agrees.crossing {Δ : DiscComparison.Disc S} {Δ' : QuaternionForms.Disc S} (h : Δ.Agrees Δ') : Δ.crossing = Δ'.crossing := by
  rw [DiscComparison.Disc.crossing, h] <;> simp [Point.depth, PreDisc.crossing]

end QuaternionForms
