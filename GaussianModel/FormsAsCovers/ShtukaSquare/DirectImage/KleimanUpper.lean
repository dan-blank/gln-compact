import GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.ExteriorProduct

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms Function Set
open Grand.Variety (ev od map_ev map_oddEmbedding)
open Gens (all)
open scoped ENNReal NNReal

variable {R R₂ ι J 𝔾 : Type} [Sections R] [OpField R₂] [Group 𝔾] [MulSemiringAction 𝔾 R] {𝒮 : ℝ × ℝ → AddSubgroup R₂} {B : Space₂ 𝒮} {x : R →ₒ R₂}
  {𝔞 𝔟 𝔫 : Gens R₂} {γ : 𝔾 → R₂ ≃+* R₂} {t u w T C a : ℝ} {b : ι → ℝ} {P : ι → R}

namespace HasImage
section
variable {Y : Space R} (h : HasImage B Y x)
include h

theorem generate₂ (t) (pa : 0 ≤ a) (pT : 0 < T) : B.G (B.Γ (t, a + T)) (⨆ s : sec R a, (B.Γ (t, T)).map (DistribSMul.toLinearMap B.Λ B.Amb (x s))) = 0 := by
  obtain l | p := le_or_gt t 0
  · exact B.G.eq_zero ((h.empty _ l).trans_le bot_le)
  obtain ⟨c, -, k⟩ := h.image p
  obtain ⟨Φ, i⟩ := k {a + T, a, 0} {(0, 1)} (by simp) (by simp) (by simpa using h.algebra.one_mem)
  have one := i.snd (ι := Unit) (P := 1) (b := 0) (T := a + T) (by simp) (by simp) (fun _ => const_mem (one_mem _)) h rfl
  have all := iSup_congr fun S : Finset (sec R a) => i.snd (ι := S) (P := (·.1.1)) (b := fun _ => a) (T := a + T) (by simp) (by simp) (·.1.2) h rfl
  simp only [Prod.mk_sub_mk, sub_zero, add_sub_cancel_left, ← ENNReal.mul_iSup] at all
  rw [← len_iSup Y.G fun s : sec R a => Y.im s T, ← len_iSup B.G fun s : sec R a => (B.Γ (t, T)).map (DistribSMul.toLinearMap B.Λ B.Amb (x s))] at all
  have le : ⨆ s : sec R a, (B.Γ (t, T)).map (DistribSMul.toLinearMap B.Λ B.Amb (x s)) ≤ B.Γ (t, a + T) :=
    iSup_le fun s => Submodule.map_le_iff_le_comap.2 fun _ m => by simpa using B.smul_mem (h.snd_mem s.2) m
  rw [len_eq_sub _ (B.len_ne_top le), sup_eq_right.2 le, all, tsub_eq_zero_iff_le]
  refine le_trans (B.G.mono_left (le_iSup_of_le () fun ξ m => ?_)) (one.trans_le (mul_le_mul_right ?_ _))
  · exact ⟨ξ, by simpa, by simp⟩
  simpa [h.generate pa pT] using Y.G.triangle (Y.Γ (a + T)) (⨆ s : sec R a, Y.im s T) ⊥

end

variable {Y : Geometry R} (h : HasImage B Y.toSpace x) [Finite ι] (mem : ∀ l, P l ∈ sec R (b l))
include h mem

theorem len_im {c 𝓓 𝓢 Φ} (i : IsImage B Y.toSpace x t c 𝓓 𝓢 Φ) (one : (0, 1) ∈ 𝓢) (mT : T ∈ 𝓓) (ma : a ∈ 𝓓) (mb : ∀ l, b l ∈ 𝓓) {s : R} (m : s ∈ sec R a) :
    B.G ((B.Γ (t, T - a)).map (DistribSMul.toLinearMap B.Λ B.Amb (ev (x s)))) (B.odd (0, b ·) (x <| P ·) (t, T)) =
      .ofReal (c * ‖Φ 0 1‖) * Y.G (Y.im (ev s) (T - a)) (relations Y.Γ b P T) := by
  have e := i.snd (ι := Option ι) (P := (·.elim (ev s) (od <| P ·))) (b := (·.elim a b)) mT (Option.rec ma mb) (Option.rec (move_mem _ m) fun l => move_mem _ (mem l)) h one
  have e' := i.snd (P := (od <| P ·)) mT mb (fun l => move_mem _ (mem l)) h one
  rw [iSup_option, iSup_option, sup_comm, Gauge.sup_left, sup_bot_eq, sup_comm, Gauge.sup_left, sup_bot_eq, mul_add] at e
  simp only [Option.elim, map_ev, map_oddEmbedding, ← e'] at e
  rw [Prod.mk_sub_mk t 0 T a, sub_zero] at e
  exact (ENNReal.add_right_inj (B.len_ne_top ((Space₂.isSub_relations (B := B) h.algebra fun l => h.snd_mem (mem l)).le (t, T)))).1 e

theorem size {c 𝓓 𝓢 Φ} (i : IsImage B Y.toSpace x t c 𝓓 𝓢 Φ) (one : (0, 1) ∈ 𝓢) (mT : T ∈ 𝓓) (zero : 0 ∈ 𝓓) (mb : ∀ l, b l ∈ 𝓓) :
    B.G (B.Γ (t, T)) (B.odd (0, b ·) (x <| P ·) (t, T)) = .ofReal (c * ‖Φ 0 1‖ * (cokernel Y.toSpace mem).size T) := by
  have := h.len_im mem i one mT zero mb (const_mem (one_mem _))
  rw [map_one, map_one, map_one, sub_zero, show DistribSMul.toLinearMap B.Λ B.Amb (1 : R₂) = .id from LinearMap.ext (one_smul _), Submodule.map_id, Space.im, Y.times_one] at this
  rw [this, ← ENNReal.ofReal_toReal (Y.ne_top le_rfl), ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]; rfl

omit [Finite ι] mem in
theorem len_Γ {c 𝓓 𝓢 Φ} (i : IsImage B Y.toSpace x t c 𝓓 𝓢 Φ) (one : (0, 1) ∈ 𝓢) (mT : T ∈ 𝓓) (zero : 0 ∈ 𝓓) :
    B.G (B.Γ (t, T)) ⊥ = .ofReal (c * ‖Φ 0 1‖ * Y.len (Y.Γ T)) := by
  have := h.size (ι := Empty) (P := 0) (b := 0) (by simp) i one mT zero (by simp)
  rw [Space₂.odd, relations, iSup_of_empty] at this
  exact this.trans (congrArg (fun Z => ENNReal.ofReal (_ * (Y.G (Y.Γ T) Z).toReal)) (iSup_of_empty _))

variable (k : Translates B Y.toSpace x γ) (hom : Y.Uniform 𝔾 C) (pt : 0 < t) (pu : 0 < u) (pT : 0 < T) (le : C * u ≤ T) (pos : B.G (B.Γ (t, u)) ⊥ ≠ 0)
include k hom pt pu le pos

include pT

end HasImage
end FormsAsCovers.Blur.Image
