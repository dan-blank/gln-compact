import GaussianModel.FormsAsCovers.Bounds.FlatModules.RankDependence
import GaussianModel.FormsAsCovers.Sheaf.RationalSheaves

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Bound.Base
open CategoryTheory Limits RamanujanBound Hall Flat
open scoped Freyd

attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

variable {Λ : Type} [Ring Λ] {V : Values}

def matrices (W : Flat.Mod Λ V) : Mat_ (SingleObj Λ) ⥤ (BigLength.finite V.R).FullSubcategory :=
  let F : SingleObj Λ ⥤ _ := ⟨fun _ => W.toAct.X, act W.toAct.ρ, fun _ => act_one _, fun a b => (act_comp _ b a).symm⟩
  have : F.Additive := ⟨map_add (act W.toAct.ρ) _ _⟩
  Freyd.matLift F

theorem matrices_map (W : Flat.Mod Λ V) {X Y} (f : X ⟶ Y) : (matrices W).map f = mat W.toAct.ρ (.of fun j i => f i j) := rfl

instance (W : Flat.Mod Λ V) : (matrices W).Additive :=
  ⟨fun {_ _ _ _} => biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by simp [matrices_map, mat]; try exact map_add ..⟩

def size (W : Flat.Mod Λ V) (A : Formula (Mat_ (SingleObj Λ))) : ℝ := len ((Formula.lift (matrices W)).obj A)

theorem _root_.FormsAsCovers.Bound.Flat.Band.IsGeneric.le {𝔹 : Band Λ} {b v} (h : 𝔹.IsGeneric b v) (f g : (ℕ → Λ → ℝ) → ℝ)
    (k : ∀ ⦃V⦄ (W : Flat.Mod Λ V), 𝔹.Depth b W → f (𝔹.weight W) ≤ g (𝔹.weight W)) (c : Continuous f := by fun_prop) (c' : Continuous g := by fun_prop) :
    f v ≤ g v := closure_minimal (by rintro _ ⟨_, W, d, rfl⟩; exact k W d) (isClosed_le c c') h.mem

theorem _root_.FormsAsCovers.Bound.Flat.Band.IsGeneric.eq {𝔹 : Band Λ} {b v} (h : 𝔹.IsGeneric b v) (f g : (ℕ → Λ → ℝ) → ℝ)
    (k : ∀ ⦃V⦄ (W : Flat.Mod Λ V), 𝔹.Depth b W → f (𝔹.weight W) = g (𝔹.weight W)) (c : Continuous f := by fun_prop) (c' : Continuous g := by fun_prop) :
    f v = g v := (h.le f g (fun _ W d => (k W d).le) c c').antisymm (h.le g f (fun _ W d => (k W d).ge) c' c)

end FormsAsCovers.Bound.Base
