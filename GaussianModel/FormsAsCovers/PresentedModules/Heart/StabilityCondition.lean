import GaussianModel.FormsAsCovers.PresentedModules.Heart.Basic
import GaussianModel.FormsAsCovers.PresentedModules.Heart.UniformRange
import GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.HeartExistence

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Language
open CategoryTheory Limits Real Set Filter Topology RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes GenericFibreTheory.Rational
open FormsAsCovers.Hall.Angles.Ordinary (Levels Coeffs ideal idealBound action good_rotate h₀ h₀_shift)
open FormsAsCovers.Hall.Angles.Regular (Divisible speed)
open FormsAsCovers.Shear (tw)
open scoped NNReal

theorem rk_rotate {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [IsTriangulated D] (σ : Stability D) (a θ X) : (σ.rotate a).rk θ X = σ.rk (θ - a) X := by
  rw [Stability.rk, show (σ.rotate a).meas X = _ from σ.meas_map (τ := σ.rotate a) (F := id) (a := a) (z := Complex.exp (a * .I))
    (fun _ _ _ _ c => ⟨c.1, show σ.below _ _ from c.2.mono, show σ.above _ _ from c.3.mono⟩) (fun _ => rfl) X, Complex.nnnorm_exp_ofReal_mul_I, one_smul,
    MeasureTheory.integral_map (by fun_prop) (by fun_prop)]
  simp only [Stability.rk, sub_sub_eq_add_sub]

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}

open RamanujanBound.Descent Hall.Angles.Ordinary in
theorem exists_isIn' (d : Divisible 𝔸) (V : Construction (centralSectionMatrices d)) :
    ∃ W : Ordinary 𝒜, W.IsIn (d.deg '' Ici 0) ∧ ∀ (R : Type) [Ring R] [BigLength R] (X Y : 𝔸.Mod R), (X ≅ Y) → Nonempty ((action d R).apply V X ≅ W.apply Y) := by
  have := hasBinaryBiproducts_of_finite_biproducts (Mat_ (Deg 𝒜))
  have among {a} (p : 0 ≤ a) : Among (d.deg '' Ici 0) ((centralSectionMatrices d).O a) := ⟨_, .refl _, fun _ => ⟨1 * a, by simpa, rfl⟩⟩
  obtain ⟨V, h⟩ := V
  induction V with
  | nil => exact ⟨[], nofun, fun _ _ _ _ _ e => ⟨e⟩⟩
  | cons x V ih =>
    obtain ⟨⟨η, p, n, a, b, left, right⟩, k⟩ := List.forall_mem_cons.1 h
    obtain ⟨W, m, ih⟩ := ih k
    obtain ⟨_, i, u⟩ : Among (d.deg '' Ici 0) x.left := left ▸ ((among le_rfl).pow n).pow a
    obtain ⟨_, j, v⟩ : Among (d.deg '' Ici 0) x.right := right ▸ ((among p.le).pow n).pow b
    refine ⟨.mk (i.inv ≫ x.hom ≫ j.hom) :: W, List.forall_mem_cons.2 ⟨⟨u, v⟩, m⟩, fun R _ _ X Y e => ih R _ _ ?_⟩
    exact (coneCongr (f := ((onMod 𝔸 R).map x.hom).app X) (f' := ((onMod 𝔸 R).map (i.inv ≫ x.hom ≫ j.hom)).app Y)
      (Functor.mapIso _ e ≪≫ ((onMod 𝔸 R).mapIso i).app Y) (Functor.mapIso _ e ≪≫ ((onMod 𝔸 R).mapIso j).app Y)
      (by simpa [-NatTrans.naturality, -NatTrans.naturality_assoc] using (((onMod 𝔸 R).map x.hom).naturality_assoc e.hom (((onMod 𝔸 R).map j.hom).app Y)).symm)).symm

def middle (r : ℕ) : ℤ := -(2 * (r + 1))

structure Angles (d : Divisible 𝔸) where
  τ (c : Coeffs) : Stability (𝔸.Mod c.R)
  good (c : Coeffs) : Hall.Angles.Regular.Good (s := d.setting c.R one_pos) (τ c) (ideal r) (idealBound r)
  size : ∃ C > 0, ∀ c X, (τ c).mass X ≤ C * ‖X‖ ∧ ‖X‖ ≤ C * (τ c).mass X
  narrow : ∀ ξ > 0, ∃ K, ∀ c X, RegularWithin d K X → (τ c).Between (-ξ) ξ X
  ranks : ∀ θ, |θ| < π / 2 → ∀ ε > 0, ∃ (V : Ordinary 𝒜) (w : ℝ≥0), V.IsIn (d.deg '' Ici 0) ∧ ∀ (c : Coeffs) (X : 𝔸.Mod c.R) (J : Finset ℤ),
    ∑ n ∈ J, |w * ((V.apply X).obj.hl 0 n).toReal - (τ c).rk θ (X⟦n - middle r⟧)| ≤ ε * (τ c).mass X

theorem nonempty_angles [NeZero r] (l : Levels 𝔸) : Nonempty (Angles l.divisible) := by
  obtain ⟨C, τ, good, size, narrow, computes⟩ := exists_uniform l
  let σ (c : Coeffs) : Stability (𝔸.Mod c.R) := (τ c).rotate (2 * (r + 1) * π)
  have mass (c X) : (σ c).mass X = (τ c).mass X := congrFun (Stability.mass_rotate _) X
  refine ⟨σ, fun c => ?_, ⟨max C 1, by positivity, fun c X => mass c X ▸ ?_⟩,
    fun ξ p => (narrow ξ p).imp fun K h c X k => ⟨(h c X k).1.mono, (h c X k).2.mono⟩, fun θ m ε pos => ?_⟩
  · have g := good_rotate (good c) (2 * (r + 1) * π)
    rwa [Complex.exp_eq_one_iff.2 ⟨r + 1, by push_cast; ring⟩, one_smul] at g
  · exact ⟨(size c X).1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (FinPart.isNorm.nonneg X)),
      (size c X).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Stability.mass_nonneg ..))⟩
  obtain ⟨V, N, p, h⟩ := computes θ m ε pos
  obtain ⟨W, degrees, iso⟩ := exists_isIn' l.divisible V
  refine ⟨W, ⟨N⁻¹, (inv_pos.2 p).le⟩, degrees, fun c X J => ?_⟩
  rw [mass]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun n _ => ?_) (h c X J)
  have e : h₀ ((action l.divisible c.R).apply V (X⟦n⟧)) = h₀ ((W.apply X)⟦n⟧) := congrArg ENNReal.toReal (Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso
    (((action l.divisible c.R).shift V X n).some ≪≫ (shiftFunctor _ n).mapIso (iso c.R X X (.refl _)).some)) 0 0)
  beta_reduce
  rw [← h₀_shift, ← e, div_eq_inv_mul, show θ + n * π = θ - 2 * (r + 1) * π + (n - middle r : ℤ) * π by simp only [middle]; push_cast; ring, ← Stability.rk_shift,
    ← rk_rotate (τ c)]
  rfl

instance [NeZero r] [Module ℝ G] (A : Rich 𝔸) : Nonempty (Angles A.divisible) := nonempty_angles A.levels

namespace Angles
variable {d : Divisible 𝔸} (Λ : Angles d) (c : Coeffs) {X : 𝔸.Mod c.R} {θ : ℝ}

theorem up {a : ℚ} (p : 0 ≤ a) (h : (Λ.τ c).below θ X) : (Λ.τ c).below θ ((tw 𝔸 c.R (d.deg a)).obj X) := by
  have : (Λ.τ c).below θ ((tw 𝔸 c.R (d.deg (1 * a))).obj X) := (Λ.good c).speed.up (Hall.Angles.Regular.speed_nonneg ..) p h
  rwa [one_mul] at this

theorem points (r : ℕ) : Points (ideal r) 0 := fun v z => by
  rw [points_ideal r v z, Complex.exp_eq_one_iff.2 ⟨-(r + 1), by push_cast; ring⟩]; simp

variable (m : |θ| < π / 2)

include m in
theorem exists_terms : ∃ (V : ℕ → Ordinary 𝒜) (w : ℕ → ℝ≥0), ∀ i, (V i).IsIn (d.deg '' Ici 0) ∧ ∀ (c : Coeffs) (X : 𝔸.Mod c.R) (J : Finset ℤ),
    ∑ n ∈ J, |w i * (((V i).apply X).obj.hl 0 n).toReal - (Λ.τ c).rk θ (X⟦n - middle r⟧)| ≤ 1 / (i + 1) * (Λ.τ c).mass X := by
  choose V w h using fun i : ℕ => Λ.ranks θ m (1 / (i + 1)) (by positivity)
  exact ⟨V, w, h⟩

def V : ℕ → Ordinary 𝒜 := (Λ.exists_terms m).choose

@[inherit_doc V] def w : ℕ → ℝ≥0 := (Λ.exists_terms m).choose_spec.choose

end Angles
end FormsAsCovers.Language
