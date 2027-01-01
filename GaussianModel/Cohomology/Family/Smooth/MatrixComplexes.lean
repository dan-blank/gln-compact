import GaussianModel.Cohomology.Family.Smooth.HomogeneousMatrices
import GaussianModel.Cohomology.GenericBundles.CokernelPresentation
import GaussianModel.Cohomology.GenericBundles.Sheaf.ExactComplex
import GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.ProjectiveSpaceAndLines
import GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.Twist

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace GaussianCohomology.Family.Smooth
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Hall.Angles.Free GaussianCohomology.Angles GaussianCohomology.Angles.Sheaf
open AddMonoidAlgebra (single)
open MvPolynomial (monomial)
variable {r : ℕ} {R ι κ μ : Type} [Ring R] [Norm R] [Neumann R] [Fintype ι] [Fintype κ] [Fintype μ] {a b c n : ℤ} {p q : Pol R (Fin (r + 1))}
  {α : ι → ℤ} {β : κ → ℤ} {γ : μ → ℤ} {A : Matrix ι κ (Pol R (Fin (r + 1)))} {B : Matrix κ μ (Pol R (Fin (r + 1)))} {X Y : (space r).Mod R}

variable (r R) in
abbrev ln (a : ℤ) := (O (space r) R (-a)).obj (unit R)

variable (r R) in
abbrev fr (α : ι → ℤ) := ⨁ fun s => ln r R (α s)

variable (a b) in
def strict : Pol R (Fin (r + 1)) →+ (line R (fun _ : Fin (r + 1) => (1 : ℤ)) (-a) ⟶ line R (fun _ => 1) (-b)) :=
  (Finsupp.liftAddHom fun m => .mk' (fun c => (Fr _ (-a)).map (ModuleCat.ofHom (.toSpanSingleton R R c)) ≫ (timesFr _ (monomial m 1) (-b) (-a)).app _)
    fun _ _ => by rw [LinearMap.toSpanSingleton_add, ModuleCat.ofHom_add, Functor.map_add, Preadditive.add_comp]).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

omit [Norm R] [Neumann R] in
theorem strict_single (m) (c : R) : strict (r := r) a b (single m c) =
    (Fr _ (-a)).map (ModuleCat.ofHom (.toSpanSingleton R R c)) ≫ (timesFr _ (monomial m 1) (-b) (-a)).app _ := Finsupp.liftAddHom_apply_single ..

variable (a b) in
def act : Pol R (Fin (r + 1)) →+ (ln r R a ⟶ ln r R b) :=
  .mk' (fun p => ObjectProperty.homMk (((space r).of R).map (strict a b p))) fun _ _ =>
    ObjectProperty.hom_ext _ ((((space r).of R).congr_map (map_add ..)).trans ((space r).of R).map_add)

theorem act_single (m) (c : R) : act a b (single m c) = (O (space r) R (-a)).map (scalar c) ≫ (timesO _ R (monomial m 1) (-b) (-a)).app _ :=
  ObjectProperty.hom_ext _ ((((space r).of R).congr_map (strict_single m c)).trans (((space r).of R).map_comp ..))

theorem act_one : act a a (1 : Pol R (Fin (r + 1))) = 𝟙 _ := by
  rw [AddMonoidAlgebra.one_def, act_single, scalar_one, CategoryTheory.Functor.map_id, Category.id_comp]; exact (bundles (space r) R).one a _

variable (α β) in
def mat : Matrix ι κ (Pol R (Fin (r + 1))) →+ (fr r R α ⟶ fr r R β) :=
  .mk' (fun A => biproduct.matrix fun s t => act _ _ (A s t)) fun _ _ => biproduct.hom_ext _ _ fun _ => biproduct.hom_ext' _ _ (by simp)

@[reassoc (attr := simp)] theorem mat_entry (s t) : biproduct.ι (fun s => ln r R (α s)) s ≫ mat α β A ≫ biproduct.π _ t = act _ _ (A s t) := by simp [mat]

theorem fr_ext {f g : fr r R α ⟶ fr r R β}
    (h : ∀ s t, biproduct.ι (fun s => ln r R (α s)) s ≫ f ≫ biproduct.π _ t = biproduct.ι (fun s => ln r R (α s)) s ≫ g ≫ biproduct.π _ t) : f = g :=
  biproduct.hom_ext _ _ fun _ => biproduct.hom_ext' _ _ fun _ => h ..

end GaussianCohomology.Family.Smooth
