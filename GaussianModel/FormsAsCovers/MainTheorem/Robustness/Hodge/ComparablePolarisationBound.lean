import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.Main
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.DeepSheafTests

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Grand.GradedComplexes FormsAsCovers.Language Transport Filter Topology Ranks

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] {A : Rich 𝔸} {g h q Ω W : G} {θ a b Δ : ℝ} {E X : 𝔸.Mod R} {κ : Kind 𝒜} {t : 𝔸.Mod R → ℝ}

theorem Like.has (l : Like A h q X E) (n : h ∈ A.nef) (s : κ.Small A q) (e : κ.Has h E) : κ.Has h X where
  thick := by
    obtain ⟨c, u⟩ := l.under
    refine squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun θ m =>
      le_of_add_le_of_nonneg_left (u.thin m.1.le m.2.le (.refl (A.nef.smul_mem m.1.le n)) κ.U) (mul_nonneg m.1.le (size_nonneg ..))) ?_
    simpa using (e.thick.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size h E))).const_mul c
  kill y m := ObjectProperty.hom_ext _ (kills_id.1 (l.kills (s.kill y m) (kills_id.2 (congrArg (·.hom) (e.kill y m)))))
  unit y m := have := e.unit y m; (l.avoids (s.unit y m) ((isFin _).ι.map_isIso (Shear.sec y.cen y.g E))).iso.isIso_hom

end FormsAsCovers.Summit.Robustness.Hodge
