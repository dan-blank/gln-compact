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

open ComplexConjugate in
theorem IsTame.conjugate (t : IsTame N φ) : IsTame N fun g => conj (φ g) :=
  ⟨by simp only [t.1, implies_true], fun h m g => by rw [t.2 h m], by simpa only [IsLip, ← map_sub, Complex.norm_conj] using t.3, t.4.conjugate⟩

variable {V : Set (GA k E)} {β : GA k E → ℝ}

theorem exists_kernel (m : V ∈ 𝓝 1) : ∃ N ≠ 0, ∃ β : GA k E → ℝ, Continuous β ∧ 0 ≤ β ∧ β 1 ≠ 0 ∧ (∀ g, β g ≠ 0 → g ∈ V) ∧
    (∀ h ∈ Spectrum.principal k N E, ∀ g, β (h * g) = β g) ∧
    ∀ g h, (∀ v, comp v g = comp v h) → |β g - β h| ≤ ‖(compArch g).1 - (compArch h).1‖ := by
  obtain ⟨W, m, mul⟩ := exists_nhds_one_split m
  obtain ⟨N, ne, sub⟩ := exists_principal_subset m
  obtain ⟨ε, pos, ball⟩ := Metric.mem_nhds_iff.1 ((Units.isOpenMap_val (R := Matrix (Fin k) (Fin k) (mixedSpace E))).image_mem_nhds
    (continuous_archGL.tendsto' 1 1 (map_one _) m))
  let p := MonoidHom.pi fun v : Place E => comp (n := k) v
  obtain ⟨H, mem⟩ : ∃ H : Subgroup (GA k E), ∀ g, g ∈ H ↔ ∃ h ∈ Spectrum.principal k N E, ∀ v, comp v h = comp v g :=
    ⟨((Spectrum.principal k N E).map p).comap p, fun _ => exists_congr fun _ => and_congr_right' funext_iff⟩
  have op : IsOpen (H : Set (GA k E)) := H.isOpen_of_mem_nhds (g := 1) ((eventually_principal ne).mono fun g m => (mem g).2 ⟨_, m, by simp⟩)
  refine ⟨N, ne, fun g => if g ∈ H then max (ε - ‖(compArch g).1 - 1‖) 0 else 0, ?_, fun g => by dsimp; positivity, by simpa, fun g z => ?_,
    fun h m g => ?_, fun g h e => ?_⟩
  · exact .if (fun g m => ((IsClopen.frontier_eq ⟨H.isClosed_of_isOpen op, op⟩).subset m).elim)
      ((continuous_const.sub ((Units.continuous_val.comp continuous_compArch).sub continuous_const).norm).max continuous_const) continuous_const
  · obtain ⟨m, z⟩ := ite_ne_right_iff.1 z
    obtain ⟨h, m, e⟩ := (mem g).1 m
    obtain ⟨a, w, o⟩ := ball (mem_ball_iff_norm.2 (show ‖(compArch g).1 - 1‖ < ε by simpa using z))
    convert mul _ w _ (sub m)
    exact GA.ext (by simp [(Spectrum.mem_principal.1 m).1, Units.ext o]) (by simp [e])
  · simp only [mul_mem_cancel_left ((mem h).2 ⟨h, m, fun _ => rfl⟩), map_mul, (Spectrum.mem_principal.1 m).1, one_mul]
  · simp only [show g ∈ H ↔ h ∈ H by simp only [mem, e]]
    split_ifs
    · grw [abs_max_sub_max_le_abs, sub_sub_sub_cancel_left, abs_norm_sub_norm_le, sub_sub_sub_cancel_right, norm_sub_rev]
    · simp

theorem decays_conv (d : Decays φ) (c : Continuous φ) (b : IsBump V β) (v : IsCompact V) : Decays (conv β φ) := fun j => by
  obtain ⟨C, d⟩ := d j
  obtain ⟨B, l, p⟩ := ((height_compact v).and (eventually_ge_atTop 0)).exists
  refine ⟨B ^ j * C, fun g => ?_⟩
  have := height_pos g
  rw [← le_div_iff₀' (by positivity), ← sub_zero (conv β φ g)]
  refine b.norm_sub_le c.locallyIntegrable fun h m => ?_
  grw [sub_zero, le_div_iff₀' (by positivity), l g h m, mul_pow, mul_assoc, d]

end FormsAsCovers.Tests.Cusp
