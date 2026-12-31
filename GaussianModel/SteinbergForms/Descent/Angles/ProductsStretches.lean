import GaussianModel.SteinbergForms.Descent.Angles.PencilInterlacing

noncomputable section

namespace SteinbergForms.Descent.Angle
open SteinbergRankThree.Picard.Slices Angles Filter Topology Real Finset Form

namespace Stretch

theorem tendsto_angle (θ : ℝ) : Tendsto (fun t : ℝ => angle (t * Complex.I) θ) (𝓝[>] 0) (𝓝 (if cos θ = 0 then θ else π * round (θ / π))) := by
  split <;> rename_i z
  · refine tendsto_nhdsWithin_congr (fun t (p : 0 < t) => left_eq_add.2 (Complex.arg_eq_zero_iff.2 ?_)) tendsto_const_nhds
    simp [ratio, z, Complex.exp_re, Complex.exp_im, -Complex.ofReal_sin, mul_assoc, p, mul_self_nonneg]
  have l := abs_sub_round (θ / π)
  generalize round (θ / π) = n at *
  obtain ⟨ψ, rfl⟩ : ∃ ψ, θ = ψ + n * π := ⟨_, (sub_add_cancel ..).symm⟩
  rw [show (ψ + n * π) / π - n = ψ / π by field, abs_div, abs_of_pos pi_pos, div_le_iff₀ pi_pos, abs_le] at l
  obtain ⟨_, _⟩ := l
  have := pi_pos
  have c : 0 < cos ψ := (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩).lt_of_ne' fun e => z (by simp [cos_add_int_mul_pi, e])
  have e : (ratio ((0 : ℝ) * Complex.I) ψ).arg = -ψ := by
    rw [← Complex.arg_mul_cos_add_sin_mul_I c (θ := -ψ) ⟨by linarith, by linarith⟩, Complex.cos_add_sin_I]; simp [ratio]
  have := ((Complex.continuousAt_arg (.inl (by simp [ratio, Complex.exp_re, -Complex.ofReal_cos, c]))).comp' (f := fun t : ℝ => ratio (t * Complex.I) ψ) (x := 0)
    (by unfold ratio; fun_prop)).tendsto.const_add (ψ + n * π)
  simp only [angle, (periodic _).int_mul n ψ]
  rw [e] at this
  convert this.mono_left nhdsWithin_le_nhds using 2; ring

end Stretch

universe u
variable {I : Type} [DecidableEq I] {C : Type u} [Triangles C] {U V : Form I} {t z : ℝ}

variable [Fintype I] (K : Conditions I C)

theorem Form.IsBlockProduct.cuts (H : V.IsBlockProduct) (S) : (K.at V S).HasCuts := (H.good K S).cuts

theorem Form.IsBlockProduct.mass_le (H : V.IsBlockProduct) : ∃ M > 0, ∀ (C : Type u) [Triangles C] (K : Conditions I C) (U : Form I) (ν : ℂ), U.IsBlockProduct → 0 < ν.im →
    Disjoint U.coins V.coins → ∀ S E, (K.at (U.stretch ν) S).mass E ≤ M * (K.at (U.stretch ν + V) S).mass E :=
  H.mass_le_of_good.imp fun _ ⟨p, l⟩ => ⟨p, fun _ _ K _ _ h q => l ((h.good K).stretch q)⟩

theorem Form.IsBlockProduct.conservative (H : V.IsBlockProduct) : ∃ M > 0, ∀ (C : Type u) [Triangles C] (K : Conditions I C) (S E),
    (K.σ (.single S)).mass E ≤ M * (K.at V S).mass E :=
  H.mass_le_of_good.imp fun _ ⟨p, l⟩ => ⟨p, fun _ _ K => by simpa [Conditions.at] using l (good_zero K)⟩

theorem Form.IsBlockProduct.total_le (H : V.IsBlockProduct) : ∃ M > 0, ∀ (C : Type u) [Triangles C] (K : Conditions I C) (S E),
    total K (V.on S) E ≤ M * (K.at V S).mass E := by
  obtain ⟨M, _, l⟩ := H.conservative.{u}
  refine ⟨(∑ T, exp (V.log T).re) * M, by positivity, fun C _ K S E => ?_⟩
  have := (K.at V S).mass_nonneg E
  rw [mul_assoc, sum_mul]
  refine sum_le_sum fun T _ => ?_
  dsimp only [on]; split
  · grw [l, at_congr K (Angle.sdiff_eq_iff.1 ‹_›)]
  · rw [zero_mul]; positivity

theorem pencil_stretch (H : U.IsBlockProduct) (h : V.IsBlockProduct) (d : Disjoint U.coins V.coins) (S) : ∃ a b, Pencil (fun ν => K.at (U.stretch ν + V) S) a b := by
  refine exists_pencil (fun _ p => ((H.good K).stretch p).add h d) (fun _ => rfl)
    (fun T ν p => (continuousAt_const.add (.clog (f := (Stretch.ratio · _)) (by unfold Stretch.ratio; fun_prop) (Stretch.slit _ p))).add continuousAt_const) (fun T => ?_) S
  let c := (U.log T).exp * (V.log T).exp * Complex.exp (-(U.log T).im * Complex.I)
  refine ⟨c * cos (U.log T).im, c * sin (U.log T).im, fun ν p => ?_⟩
  rw [add_log, stretch_log, ← Stretch.ratio, Complex.exp_add, Complex.exp_add, Complex.exp_log (Stretch.ratio_ne _ p), Stretch.ratio]; ring

variable {S : Finset I} {E : C}

structure Steady (U V : Form I) (S : Finset I) (E : C) (z : ℝ) : Prop where
  left : U.IsBlockProduct
  right : V.IsBlockProduct
  disjoint : Disjoint U.coins V.coins
  corner : Disjoint S U.coins
  charge : ∀ t > (0 : ℝ), ((K.σ ((U.weight.stretch (t * Complex.I)).mul (V.on S) U.coins)).Z E).re = z

variable {K}

end SteinbergForms.Descent.Angle
