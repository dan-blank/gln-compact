import GaussianModel.MaassForms.AdicConstants.Completion.Value
import GaussianModel.MaassForms.AdicConstants.LargeMatrices.Defs
import GaussianModel.MaassForms.RemoteFields.Depth.Basic
import GaussianModel.Foundations.Motives.Reductions.Order

noncomputable section
namespace Maass.Adic
open Filter Topology GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Sheaf GaussianFoundations.Motives Lin.Sub Remote MeasureTheory

variable {τ : Scale} {L k : Lin} [World L] [Tensor k] {𝒱 : Ultrafilter ℕ} (𝓦 : Wide τ ℚ L) (w : Spot ℚ) {f : L.Map Unit Unit} {C : ℝ}

def HasSize (f : L.Map Unit Unit) (C : ℝ) : Prop :=
  Bdl f.graph ∧ ∃ D : Spot ℚ →₀ ℝ, D w = C ∧ deg (Sum.elim (fun _ => 0) fun _ => Finsupp.linearCombination ℝ 𝓦.div D) f.graph = 0

structure IsDeep (hat : Point (FieldUltrapower 𝒱 L) k) : Prop where
  rk_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) : rk (X.map f) ≤ rk ((hat (udiag 𝒱 L X)).map f)
  bounded {f : ℕ → L.Map Unit Unit} {C} : (∀ᶠ m in 𝒱, HasSize 𝓦 w (f m) C) → ∃ g, Reduces hat f g
  null {f : ℕ → L.Map Unit Unit} : (∀ C, ∀ᶠ m in 𝒱, HasSize 𝓦 w (f m) C) → Reduces hat f 0

variable [Sheaves L]

private theorem ideal_le (b : Bdl f.graph) {P Q : L.Div} (p : 0 ≤ P) (q : 0 ≤ Q) (d : deg (Sum.elim (fun _ => 0) fun _ => P - Q) f.graph = 0) :
    ideal P ≤ (sheaf f.graph).map .fst ∧ ideal P • (sheaf f.graph).map .snd ≤ ideal Q := by
  have i : sheaf f.graph ⊓ .ker .fst ≤ ⊥ := le_bot_iff.2 <| sat_eq_bot.1 <| by
    simpa [sat_sheaf b] using rk_exact .fst f.graph
  have e : (sheaf f.graph ⊓ ideals (Sum.elim (fun _ => P) fun _ => Q)).map .fst = ideal P := by
    refine Sheaf.eq_of_le (by rw [map_le_iff]; intro x h; simpa using mem_ideals.1 h.2 (.inl ())) (by simp [sat_sheaf b]) ?_
    rw [height_map_eq (F := sheaf f.graph ⊓ _) fun x h z => i ⟨h.1, z⟩, height_inf_ideals (by simp [p, q]) b, height_ideal p]
    have := Degrees.vol_add (Sum.elim (fun _ => 0) fun _ => P - Q) (-P) f.graph
    rw [show (fun i : Unit ⊕ Unit => Sum.elim (fun _ => 0) (fun _ => P - Q) i + -P) = fun i => -Sum.elim (fun _ => P) (fun _ => Q) i by
      funext i; cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> abel] at this
    simp [deg, ddeg, this] at d ⊢; linarith
  refine ⟨e.ge.trans (map_mono _ inf_le_left), ?_⟩
  rw [smul_map _ (by simp), map_le_iff]
  intro x h
  obtain ⟨y, m, s⟩ := mem_map.1 (e.ge (mem_pow.1 (smul_le_pow _ _ h) (.inl ())))
  obtain rfl : y = x := sub_eq_zero.1 (i (mem_inf.2 ⟨sub_mem m.1 (smul_le_self _ _ h), by rw [Lin.Sub.mem_comap, _root_.map_sub, s]; simp⟩))
  simpa using mem_ideals.1 m.2 (.inr ())

variable [Places L] {v : L.Place} {t : ℝ}

variable {𝓦 w} in
private theorem hasOrder_sum (o : HasOrder v (𝓦.div w) t) (p : 0 < t) {D : Spot ℚ →₀ ℝ} (h : 0 ≤ D) :
    HasOrder v (Finsupp.linearCombination ℝ 𝓦.div D) (D w * t) := by
  classical
  refine (HasOrder.sum (t := fun u => D u * if u = w then t else 0) fun u _ => .smul ?_ (h u)).congr (by simp +contextual)
  split_ifs with n
  · exact n ▸ o
  have := ordAt_inf (𝓦.div_nonneg u) (𝓦.div_nonneg w) v
  rw [𝓦.div_inf n, (HasOrder.zero v).ordAt, o.ordAt, eq_comm] at this
  exact hasOrder_iff.2 ⟨𝓦.div_nonneg u, le_rfl, by simpa [p.not_ge] using this⟩

variable {𝓦 w} in
theorem HasSize.rkAt (s : HasSize 𝓦 w f C) (o : HasOrder v (𝓦.div w) t) (p : 0 < t) {h : ℝ} (z : 0 ≤ h) :
    (C ≤ h → 1 ≤ rkAt v (h * t) .fst f.graph) ∧ (h < -C → rkAt v (h * t) .snd f.graph ≤ 0) := by
  obtain ⟨b, D, rfl, d⟩ := s
  have P := hasOrder_sum o p (posPart_nonneg D)
  have Q := hasOrder_sum o p (negPart_nonneg D)
  obtain ⟨x, y⟩ := ideal_le b P.effective Q.effective (by rwa [← _root_.map_sub, posPart_sub_negPart])
  rw [rkAt_eq _ _ _ b, rkAt_eq _ _ _ b]
  refine ⟨fun l => ?_, fun l => ?_⟩
  · grw [tail_anti x, P.tail_ideal (by positivity)]
    simp [posPart_def, p, l.not_gt, z.not_gt]
  · have := tail_anti y v (h * t)
    rw [Q.tail_ideal (by positivity), P.tail_smul _ (by positivity)] at this
    simpa [posPart_def, negPart_def, p, show h * t < -(D w * t) by nlinarith, show D w ≤ 0 by linarith, (mul_nonneg z p.le).not_gt] using this

end Maass.Adic
