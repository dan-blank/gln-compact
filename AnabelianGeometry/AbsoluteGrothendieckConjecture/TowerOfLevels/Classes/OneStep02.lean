import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.Basic02

namespace AbsoluteGrothendieck.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.W77 (NonprincipalUltrafilter)
open Classical
variable {p : ℕ} [Fact p.Prime]

theorem cl_form_single {h : ℕ} (c : Fin h → ℂ_[p]) (i : Fin h) : form c (Pi.single i 1) = c i := by
  unfold form
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]
  simp

theorem cl_frm_ι {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z') (j : Fin (M.d + 1))
    (y : Fin M'.h → z'.G.CC) : z'.G.frm (z'.c (s.ι j)) y = ∑ i, z'.G.io (z.c j i) * s.πC y i := by
  have h1 : ∀ i', z'.c (s.ι j) i' = ∑ i, GaussFieldAbelConverse.zc p (s.π (Pi.single i' 1) i) * z.c j i := fun i' => by
    rw [← cl_form_single (z'.c (s.ι j)) i', s.hc]; rfl
  simp only [GaussField₂.frm, Step.πC, h1, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, GaussField₂.zp, RingHom.comp_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

theorem cl_frm_φ {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z') (c : Fin M.h → ℂ_[p])
    (y : Fin M.h → z.G.CC) : s.φ (z.G.frm c y) = ∑ i, z'.G.io (c i) * s.φ (y i) := by
  simp only [GaussField₂.frm, map_sum, map_mul, s.mapCompEmbedding]

theorem cl_frm_norm {g h : ℕ} (G : GaussField₂ p g) (c : Fin h → ℂ_[p]) (y : Fin h → G.CC) (B : ℝ) (hy : ∀ i, ‖y i‖ ≤ B) :
    ‖G.frm c y‖ ≤ (∑ i, ‖c i‖) * B := by
  unfold GaussField₂.frm
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, G.io_norm]
  exact mul_le_mul_of_nonneg_left (hy i) (norm_nonneg _)

theorem cl_tφ {K L : Type} [NormedField K] [NormedField L] (φ : K →+* L) (hφ : ∀ a, ‖φ a‖ = ‖a‖) {f : ℕ → K}
    {a : K} (h : Tendsto f NonprincipalUltrafilter (𝓝 a)) : Tendsto (fun t => φ (f t)) NonprincipalUltrafilter (𝓝 (φ a)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at *
  simpa only [← map_sub, hφ] using h

variable {X : Ctx p} {A : Arith X} 

end
end AbsoluteGrothendieck.LevelTower.Cl
