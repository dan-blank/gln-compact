import GaussianModel.FormsAsCovers.QuantitativeTransport.OrdinaryComplexes.SmallTwists
import GaussianModel.FormsAsCovers.PresentedModules.Heart.UniformRange
import GaussianModel.FormsAsCovers.PresentedModules.Heart.TwistClass

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Rate.Fast
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes GenericFibreTheory.Rational FormsAsCovers.Language
open FormsAsCovers.Hall.Angles.Ordinary (Levels Coeffs ideal idealBound action good_rotate h₀ h₀_shift)
open FormsAsCovers.Hall.Angles.Regular (Divisible speed)
open FormsAsCovers.Shear (tw)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R]

structure Kernel (d : Divisible 𝔸) (σ : Stability (𝔸.Mod R)) (θ ε : ℝ) (ξ : ℚ) where
  V : Ordinary 𝒜
  w : ℝ
  pos : 0 < w
  length : V.length = 4 * (r + 1)
  short : V.IsIn (d.deg '' Set.Icc 0 ξ)
  ranks (X : 𝔸.Mod R) (J : Finset ℤ) : ∑ n ∈ J, |w * ((V.apply X).obj.hl 0 n).toReal - σ.rk θ (X⟦n - middle r⟧)| ≤ ε * σ.mass X

structure Frame (d : Divisible 𝔸) extends Angles d where
  kernel (c : Coeffs) {θ ε : ℝ} {ξ : ℚ} : |θ| < π / 2 → 0 < ε → 0 < ξ → Nonempty (Kernel d (τ c) θ ε ξ)

open RamanujanBound.Descent Hall.Angles.Ordinary in
theorem exists_brief (d : Divisible 𝔸) {ξ : ℚ} {N} (V : Short.Brief (centralSectionMatrices d) ξ N) :
    ∃ W : Ordinary 𝒜, W.length = N ∧ W.IsIn (d.deg '' Set.Icc 0 ξ) ∧ ∀ (R : Type) [Ring R] [BigLength R] (X Y : 𝔸.Mod R), (X ≅ Y) → Nonempty ((action d R).apply V X ≅ W.apply Y) := by
  have := hasBinaryBiproducts_of_finite_biproducts (Mat_ (Deg 𝒜))
  have among {a} (p : a ∈ Set.Icc 0 ξ) : Among (d.deg '' Set.Icc 0 ξ) ((centralSectionMatrices d).O a) := ⟨_, .refl _, fun _ => ⟨1 * a, by rwa [one_mul], rfl⟩⟩
  obtain ⟨V, rfl, h⟩ := V
  induction V with
  | nil => exact ⟨[], rfl, nofun, fun _ _ _ _ _ e => ⟨e⟩⟩
  | cons x V ih =>
    obtain ⟨⟨η, p, lt, n, a, b, left, right⟩, k⟩ := List.forall_mem_cons.1 h
    replace lt := (Rat.cast_lt.1 lt).le
    obtain ⟨W, len, m, ih⟩ := ih k
    obtain ⟨_, i, u⟩ : Among (d.deg '' Set.Icc 0 ξ) x.left := left ▸ ((among ⟨le_rfl, p.le.trans lt⟩).pow n).pow a
    obtain ⟨_, j, v⟩ : Among (d.deg '' Set.Icc 0 ξ) x.right := right ▸ ((among ⟨p.le, lt⟩).pow n).pow b
    refine ⟨.mk (i.inv ≫ x.hom ≫ j.hom) :: W, congrArg (· + 1) len, List.forall_mem_cons.2 ⟨⟨u, v⟩, m⟩, fun R _ _ X Y e => ih R _ _ ?_⟩
    exact (coneCongr (f := ((onMod 𝔸 R).map x.hom).app X) (f' := ((onMod 𝔸 R).map (i.inv ≫ x.hom ≫ j.hom)).app Y)
      (Functor.mapIso _ e ≪≫ ((onMod 𝔸 R).mapIso i).app Y) (Functor.mapIso _ e ≪≫ ((onMod 𝔸 R).mapIso j).app Y)
      (by simpa [-NatTrans.naturality, -NatTrans.naturality_assoc] using (((onMod 𝔸 R).map x.hom).naturality_assoc e.hom (((onMod 𝔸 R).map j.hom).app Y)).symm)).symm

end FormsAsCovers.Rate.Fast
