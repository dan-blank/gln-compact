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

omit [Norm R] [Neumann R] in
theorem IsForm.coeff (h : IsForm a p) {m} (n : wt m ≠ a) : p.coeff m = 0 := by
  induction h with
  | zero => rfl
  | add _ _ x y => simp [x, y]
  | single c e => exact Finsupp.single_eq_of_ne (by rintro rfl; exact n e)

theorem IsForm.faithful (h : IsForm (b - a) p) (z : act a b p = 0) : p = 0 := by
  ext m
  by_cases! w : wt m ≠ b - a
  · exact h.coeff w
  have has {m : Fin (r + 1) →₀ ℕ} (w : wt m = b - a) : (Signs.poly (fun _ => (1 : ℤ)) (-b)).Has (-a) (expo m) :=
    Signs.has_poly.2 ⟨m, rfl, by rw [← weight_exponent]; change wt m + _ = _; omega⟩
  have e : gen _ (-a) _ ≫ (strict a b p).app (-a) ≫ coef _ ⟨_, has w⟩ = ModuleCat.ofHom (.toSpanSingleton R R (p.coeff m)) := by
    clear z
    induction h with
    | zero => rw [map_zero]; exact (_ ≫= zero_comp).trans (by ext; simp)
    | add _ _ x y => rw [map_add]; exact (_ ≫= Preadditive.add_comp ..).trans (by rw [Preadditive.comp_add, x, y]; ext; simp)
    | @single l c d =>
      rw [strict_single, timesFr, map_lift, gen_lift_assoc, gen_act, Category.assoc]
      refine (_ ≫= ι_coef ⟨_, has d⟩ ⟨_, has w⟩).trans ?_
      have : expo l = expo m ↔ l = m := by simp [funext_iff, Finsupp.ext_iff]
      ext; by_cases e : l = m <;> simp [this, e]
  have g {c} (l : a ≤ c) := (good_iff.1 (Cells.good (𝔸 := space r) (ModuleCat.of R R) (le_add_ρ _ (neg_le_neg l)))).1
  have := g le_rfl; have := g (c := b) (by rw [wt_eq] at w; omega)
  have o : erank ((strict a b p).app (-a)) = 0 := (hrank_of_map_eq_imageLength (𝔸 := space r) (strict a b p) (-a)).symm.trans (congr(hrank ($z).hom (-a) 0).trans (hrank_zero ..))
  have l := (congrArg erank e).ge.trans ((imageLength_comp_le_right ..).trans ((imageLength_comp_le_left ..).trans o.le))
  simpa using congr($(LinearMap.range_eq_bot.1 (eq_bot_of_null (N := R) (nonpos_iff_eq_zero.1 l))) (1 : R))

variable (α β) in
def mat : Matrix ι κ (Pol R (Fin (r + 1))) →+ (fr r R α ⟶ fr r R β) :=
  .mk' (fun A => biproduct.matrix fun s t => act _ _ (A s t)) fun _ _ => biproduct.hom_ext _ _ fun _ => biproduct.hom_ext' _ _ (by simp)

@[reassoc (attr := simp)] theorem mat_entry (s t) : biproduct.ι (fun s => ln r R (α s)) s ≫ mat α β A ≫ biproduct.π _ t = act _ _ (A s t) := by simp [mat]

theorem fr_ext {f g : fr r R α ⟶ fr r R β}
    (h : ∀ s t, biproduct.ι (fun s => ln r R (α s)) s ≫ f ≫ biproduct.π _ t = biproduct.ι (fun s => ln r R (α s)) s ≫ g ≫ biproduct.π _ t) : f = g :=
  biproduct.hom_ext _ _ fun _ => biproduct.hom_ext' _ _ fun _ => h ..

theorem Graded.faithful {A'} (h : Graded α β A) (k : Graded α β A') (e : mat α β A = mat α β A') : A = A' := Matrix.ext fun s t => sub_eq_zero.1 <|
  IsForm.faithful (a := α s) (b := β t) (sub_eq_add_neg (A s t) _ ▸ (h s t).add (by simpa [← AddMonoidAlgebra.one_def] using (k s t).mul (.single (m := 0) (-1) rfl)))
    (by rw [map_sub, ← mat_entry, e, mat_entry, sub_self])

end GaussianCohomology.Family.Smooth
