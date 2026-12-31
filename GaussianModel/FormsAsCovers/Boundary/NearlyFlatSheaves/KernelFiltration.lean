import GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.ConeSlices
import GaussianModel.FormsAsCovers.Boundary.FormalLimit.Defs

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Boundary.Tower
open RamanujanBound.Descent (cone toCone tri_cone ext_cone)

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {σ : Stability D} {A B C W : D} {θ : ℝ}

def fib (f : A ⟶ B) : D := (IsTri.cocone f).choose

def fibι (f : A ⟶ B) : fib f ⟶ A := (IsTri.cocone f).choose_spec.choose

theorem tri_fib (f : A ⟶ B) : IsTri (fibι f) f := (IsTri.cocone f).choose_spec.choose_spec

variable [IsTriangulated D]

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {y z K : Form 𝒜} {Z : Set (Form 𝒜)} {θ : ℝ} {M N X : 𝔸.Mod R} {g : G}

variable (σ g) in
structure IsFlat : Prop where
  below {θ : ℝ} {X : 𝔸.Mod R} : σ.below θ X → σ.below θ ((tw g).obj X)
  above {θ : ℝ} {X : 𝔸.Mod R} : σ.above θ X → σ.above θ ((tw g).obj X)
  proj (θ : ℝ) (X : 𝔸.Mod R) : σ.proj θ ((tw g).obj X) = σ.proj θ X

theorem IsFlat.mass (h : IsFlat σ g) (X) : σ.mass ((tw g).obj X) = σ.mass X := by
  have e (θ a) : σ.proj θ (σ.lo a ((tw g).obj X)) = σ.proj θ (σ.lo a X) := ((σ.proj_additive θ).iso
    (Slicing.Cuts.loIso ⟨(σ.isExt a X).map (tw g), h.below (σ.below_lo ..), h.above (σ.above_hi ..)⟩)).trans (h.proj ..)
  exact mul_left_cancel₀ two_ne_zero (by simp only [← σ.integral_rk, σ.rk_eq_sub, e])

theorem tri_res (y : Form 𝒜) (X : 𝔸.Mod R) : IsTri (mulBy y X) (ObjectProperty.homMk (toCone _) : _ ⟶ res y X) := FinPart.isTri_iff.2 (tri_cone _)

@[reassoc] theorem comp_mulBy (f : M ⟶ N) : f ≫ mulBy y N = mulBy y M ≫ (tw y.g).map f := ObjectProperty.hom_ext _ (comp_times _)

variable (σ y θ M N) in
structure Image where
  p : M ⟶ N
  i : N ⟶ (tw y.g).obj M
  comm : p ≫ i = mulBy y M
  ker : ∃ q : N ⟶ σ.lo (θ - π / 2) (res y M), IsTri p q
  coker : ∃ q : _ ⟶ σ.hi (θ - π / 2) (res y M), IsTri i q
  flat : IsFlat σ y.g
  src : σ.Between θ (θ + π / 4) M

namespace Image
variable (h : Image σ y θ M N)
include h

theorem tgt : σ.Between θ (θ + π / 4) N :=
  ⟨h.coker.choose_spec.isExt.above₁ (h.flat.above h.src.1) (σ.above_hi ..), h.ker.choose_spec.isExt.below₂ h.src.2 (σ.below_lo ..).mono⟩

def kerIso : (σ.lo (θ - π / 2) (res y M))⟦(-1 : ℤ)⟧ ≅ fib h.p := (h.ker.choose_spec.inv.choose_spec.cocone_unique (tri_fib _)).choose

theorem layer : σ.Between θ (θ + π / 2) (fib h.p) := ⟨(tri_fib _).isExt.above₁ h.src.1 h.tgt.1, ((σ.below_lo ..).shift (-1)).of_iso h.kerIso⟩

@[reassoc] theorem comm' : h.i ≫ (tw y.g).map h.p = mulBy y N :=
  (tri_fib h.p).cancel_right ((h.layer.2.shift (θ := θ) 1).perp (h.flat.above h.tgt.1)) (by rw [reassoc_of% h.comm, comp_mulBy])

end Image

variable {N : ℕ → 𝔸.Mod R} (h : ∀ k, Image σ y θ (N k) (N (k + 1)))

def power : ∀ k, N 0 ⟶ N (k + 1)
  | 0 => (h 0).p
  | k + 1 => power k ≫ (h (k + 1)).p

end FormsAsCovers.Boundary.Flat
