import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Rounding
import GaussianModel.AllRanks.Complexes.Main

noncomputable section
namespace FormsAsCovers.Blur.Letters
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Pairing Grand Grand.GradedComplexes Function
open scoped ModuleCat.Algebra

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r e b : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {M N : GradedModule₂ 𝒜 R} {C η : ℝ}

theorem IsRegular.cone (h : IsRegular 𝔸 M) (z : 𝔸.x 0 = 0) : IsRegular (rayCoords 𝔸).cone.axes ((coneF 𝔸 R).obj M) := fun d => by
  obtain ⟨p, top⟩ := exists_isTop (((rayHom 𝔸).res R).obj M) (ray_stable 𝔸) (rayCoords 𝔸)
  rw [← cone_zero z] at top
  have l : (0 : ℤ) ≤ d • 1 := by simp
  have g (b : ℤ) (l : 0 ≤ b) : (rayCoords 𝔸).cone.axes.Good (((rayCoords 𝔸).top.res R).obj (((rayHom 𝔸).res R).obj M)) b :=
    (Hom.good_res_iff _).2 ((Hom.good_res_iff _).2 (by lift b to ℕ using l; simpa using h b))
  exact ((top fun _ => id).good fun b k => @IsIso.mono_of_iso _ _ _ _ _ (good_iff.1 (g b (l.trans k))).1).2 l fun b k => g b (l.trans k)

variable [BigLength R]

theorem IsNear.mono {f : M ⟶ N} {δ} (h : IsNear 𝔸 b f η) (l : η ≤ δ) : IsNear 𝔸 b f δ :=
  ⟨h.nonneg.trans l, fun d k => (h.le d k).trans (by gcongr)⟩

theorem IsNear.cone {f : M ⟶ N} (h : IsNear 𝔸 b f η) : IsNear (rayCoords 𝔸).cone.axes b ((coneF 𝔸 R).map f) ((b + 1 : ℕ) * η) := by
  refine ⟨mul_nonneg (by positivity) h.nonneg, fun d l => (near_window (((rayHom 𝔸).res R).map f) (b := d • 1) (d + 1)
    (fun k _ => natCast_zsmul 𝔸.h k ▸ h.le k (by omega)) (by simp)).trans (add_le_add (mul_le_mul' le_rfl ?_) ?_)⟩
  · exact (moduleLength_mono (by rintro _ ⟨m, h, rfl⟩; exact ⟨_, ⟨⟨m, h⟩, rfl⟩, rfl⟩)).trans
      (moduleLength_map_le (window (((rayHom 𝔸).res R).obj N) (.Ici 0) (d • 1)).subtype (((coneF 𝔸 R).map f).app (d • 1)).hom.range)
  · grw [l, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

theorem IsFinite.cone (h : IsFinite M) : IsFinite ((coneF 𝔸 R).obj M) := window_ne_top fun _ => h _

variable (𝔸)

end FormsAsCovers.Blur.Letters
