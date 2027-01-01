import GaussianModel.AllRanks.CuspForms.RapidDecay
import GaussianModel.Ramanujan.Automorphic.Spectrum.CongruenceSubgroups

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Tests.Cusp

open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum Grand.Cusp Filter Topology mixedEmbedding
open Bounded (IsBump IsKernel conv)
open scoped Matrix.Norms.Operator Classical Pointwise

section

variable {R X Y : Type} [NormedRing R] [NormedAddCommGroup X] [NormedAddCommGroup Y] {f : Rˣ → X} {g : Rˣ → Y}

def IsLip (f : Rˣ → X) : Prop := ∀ C, IsCompact C → ∃ L, ∀ a ∈ C, ∀ b ∈ C, ‖f a - f b‖ ≤ L * ‖a.1 - b.1‖

theorem IsLip.prod (h : IsLip f) (k : IsLip g) : IsLip fun a => (f a, g a) := fun C c =>
  let ⟨L, h⟩ := h C c; let ⟨M, k⟩ := k C c
  ⟨max L M, fun a p b q => (max_le_max (h a p b q) (k a p b q)).trans (max_mul_of_nonneg _ _ (norm_nonneg _)).ge⟩

theorem IsLip.comp [ProperSpace X] {F : X → Y} (h : IsLip f) (l : LocallyLipschitz F) : IsLip fun a => F (f a) := fun C c => by
  obtain ⟨L, h⟩ := h _ (c.insert 1)
  obtain ⟨r, le⟩ := c.bddAbove_image (f := fun a => L * ‖a.1 - 1‖) (by fun_prop)
  obtain ⟨M, l⟩ := l.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall (f 1) r)
  have m {a} (p : a ∈ C) := mem_closedBall_iff_norm.2 ((h a (.inr p) 1 (.inl rfl)).trans (le ⟨a, p, rfl⟩))
  exact ⟨M * L, fun a p b q => by grw [l.norm_sub_le (m p) (m q), h a (.inr p) b (.inr q), mul_assoc]⟩

theorem isLip_smooth [NormedSpace ℝ R] [NormedSpace ℝ X] {F : R → X} (h : ∀ a : Rˣ, ContDiffAt ℝ 1 F a) (e : ∀ a, f a = F a) : IsLip f := fun C c => by
  obtain ⟨L, h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := F) (c.image Units.continuous_val) <| Set.forall_mem_image.2 fun a _ =>
    let ⟨L, U, m, h⟩ := (h a).exists_lipschitzOnWith; ⟨L, U, nhdsWithin_le_nhds m, h⟩
  exact ⟨L, fun a p b q => by rw [e, e]; exact h.norm_sub_le ⟨a, p, rfl⟩ ⟨b, q, rfl⟩⟩

end

variable {E : Type} [Field E] [NumberField E] {k N M : ℕ} {φ : GA k E → ℂ}

structure IsTame (N : ℕ) (φ : GA k E → ℂ) : Prop where
  left (γ g) : φ (global γ * g) = φ g
  level : ∀ h ∈ Spectrum.principal k N E, ∀ g, φ (g * h) = φ g
  lipschitz (g) : IsLip fun a => φ (g * archGL a)⁻¹
  decays : Decays φ

theorem IsTame.mono (t : IsTame N φ) (d : N ∣ M) : IsTame M φ := ⟨t.1, fun h m => t.2 h (principal_le d m), t.3, t.4⟩

variable {V : Set (GA k E)} {β : GA k E → ℝ}

end FormsAsCovers.Tests.Cusp
