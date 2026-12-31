import GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.PolynomialConditionTwists
import GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.Main
import GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.ProjectiveGenerators
import GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.IdealConditionConstant

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Rational
open CategoryTheory Limits Real Set Filter Topology RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Descent ZeroObject
open FormsAsCovers.Hall.Angles.Ordinary (Levels Construction centralSectionMatrices action ordinary_ranks good_rotate h₀ h₀_shift isLength_h₀)
open FormsAsCovers.Hall.Angles.Regular (Divisible pow)
open FormsAsCovers.Tests (Ample)
open FormsAsCovers.Shear (tw Slopes)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} (R : Type) [Ring R] [BigLength R] {T : Set G}

def Ordinary.IsIn (T : Set G) (V : Ordinary 𝒜) : Prop := ∀ x ∈ V, (∀ i, (x.left.X i).g ∈ T) ∧ ∀ i, (x.right.X i).g ∈ T

def Among (T : Set G) (X : Mat_ (Deg 𝒜)) : Prop := ∃ (Y : Mat_ (Deg 𝒜)) (_ : X ≅ Y), ∀ i, (Y.X i).g ∈ T

theorem Among.pow [HasBinaryBiproducts (Mat_ (Deg 𝒜))] {X : Mat_ (Deg 𝒜)} (h : Among T X) : ∀ n, Among T (pow X n)
  | 0 => ⟨⟨Empty, Empty.elim⟩, (isZero_zero _).iso ((IsZero.iff_id_eq_zero _).2 (funext nofun)), nofun⟩
  | n + 1 => by
    obtain ⟨Y, e, a⟩ := h.pow n
    obtain ⟨Z, f, b⟩ := h
    let W : Mat_ (Deg 𝒜) := ⟨Y.ι ⊕ Z.ι, Sum.elim Y.X Z.X⟩
    have sum (F : Y.ι ⊕ Z.ι → Mat_ (Deg 𝒜)) : (⨁ fun i => F (.inl i)) ⊞ (⨁ fun i => F (.inr i)) ≅ ⨁ F :=
      ⟨biprod.desc (biproduct.desc fun i => biproduct.ι F (.inl i)) (biproduct.desc fun i => biproduct.ι F (.inr i)),
        biproduct.desc fun | .inl i => biproduct.ι (fun i => F (.inl i)) i ≫ biprod.inl | .inr i => biproduct.ι (fun i => F (.inr i)) i ≫ biprod.inr,
        biprod.hom_ext' _ _ (biproduct.hom_ext' _ _ (by simp)) (biproduct.hom_ext' _ _ (by simp)), biproduct.hom_ext' _ _ (by simp)⟩
    exact ⟨W, biprod.mapIso (e ≪≫ Y.isoBiproductEmbedding) (f ≪≫ Z.isoBiproductEmbedding) ≪≫ sum (fun i => (Mat_.embedding _).obj (W.X i)) ≪≫
      W.isoBiproductEmbedding.symm, Sum.rec a b⟩

variable [Module ℝ G] [Algebra ℚ R] (d : Divisible 𝔸) (A : Ample 𝔸)

structure Heart where
  τ : Stability (𝔸.Mod R)
  complete : Shear.IsComplete τ
  size : ∃ C > 0, ∀ X, τ.mass X ≤ C * ‖X‖ ∧ ‖X‖ ≤ C * τ.mass X
  E : Explicit τ
  degrees (i) : (E.V i).IsIn (d.deg '' Ici 0)
  uniform (i X) : |E.w i * (((E.V i).apply X).obj.hl 0 E.j).toReal - τ.rk 0 X| ≤ 1 / (i + 1) * τ.mass X
  total (i X) (J : Finset ℤ) : ∑ j ∈ J, |E.w i * (((E.V i).apply X).obj.hl 0 j).toReal - τ.rk 0 (X⟦j - E.j⟧)| ≤ 1 / (i + 1) * τ.mass X
  points (X : 𝔸.Mod R) (c : ℝ) : (∀ q, X.obj.chi (d.deg q) = c) → Shear.rank τ X = c
  unit : ℚ
  pos : 0 < unit
  unit_eq : unit = smallUnit r (Hall.Angles.Ordinary.idealBound r)
  nef : d.deg unit ∈ A.nef
  β : ℝ
  steps : ℝ → ℕ
  fits : (Labels.perfect R A nef).Fits τ β steps
  slopes (F : 𝔸.Mod R) : (∀ᶠ a in atTop, ∀ j ≠ 0, F.obj.hl (d.deg a) j = 0) →
    ∀ᶠ a in atTop, Slopes τ (fun X => Shear.rank τ ((tw 𝔸 R (d.deg unit)).obj X)) (1 / 2) 2 ((tw 𝔸 R (d.deg a)).obj F)

example [Algebra ℚ B] {C : Type*} [Category C] [Abelian C] [SemiLength C] (Γ W : Sheaf.Free 𝒜 ⥤ C) [Γ.Additive] [W.Additive] [Sheaf.Alike Γ W 1]
    (H : Heart ((small_family_free 𝒜).generators Γ).some.R d A) {J : Type} [Fintype J] (g : J → ℝ) (mem) {first last} (zero : g first = 0) (one : g last = 1) {t t' L} :=
  H.E.setting (g · • d.deg H.unit) (H.fits.twists g mem zero one) (fun _ => rfl) (Sheaf.Values.eval _ Γ W) H.complete (t := t) (t' := t') (L := L)

end FormsAsCovers.GenericFibreTheory.Rational
