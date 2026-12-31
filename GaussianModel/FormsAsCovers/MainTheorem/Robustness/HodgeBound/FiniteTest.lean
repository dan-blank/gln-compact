import GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.DirectImage
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.Defs
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.ExactFunctor
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.UniformBound
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.AmpleDegree
import GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.ConeSlicing

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Fibres Filter NumberField
open Grand (HasField frank)
open Grand.Limit (Divisors IsConvex)
open Grand.Variety (Consts HasPoints)
open GaussianFoundations.Laurent (OpField)
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ob_eq_ob_iff_nonempty_iso)
open FormsAsCovers.Tests.Global (Lattices)
open FormsAsCovers.Graph (Pair IsGauss)
open Period.Local (euler)

variable {P P' : Type} [Divisors P] [Divisors P'] {d : ℕ} [NeZero d] {X : Summit.Model P d} {X' : Summit.Model P' d} {H : (convex P).Convex} {H' : (convex P').Convex}
  {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero n] [NeZero N] {pr : P → Pair n} {w : Lattices n N → ℝ} {Z : P → ℝ} {σ a : ℝ}
  {V : Type} [Ring V] [Algebra ℚ V] [BigLength V]

section
variable {Y : X.Over}

variable (H V Y) in
abbrev theoryOf : Tests.Sheaves P := (Y.all.cox H).sheaves (Y.all.regular H) V

theorem polars_values {p : Tests.Sheaves P → Prop} (h : ∀ᶠ T in theories P d, p T) :
    ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} (Y : X.Over) (V : Type) [Ring V] [Algebra ℚ V] [BigLength V], p (theoryOf H V Y) := by
  obtain ⟨S, sub, count, le⟩ := mem_countableGenerate_iff.1 (eventually_theories.1 h)
  choose u c e using sub
  exact ((eventually_countable_ball count).2 fun _ m => polars_mem (Submodule.subset_span (c m))).mono fun H k X Y V _ _ _ =>
    le (fun _ m => (e m).le ⟨⟨_, k _ m⟩, c m, rfl⟩) ⟨_, _, _, _, _, _, _, _, _, rfl⟩

def LiesOn (Z : P → ℝ) (E : (Y.all.axes H).Mod V) : Prop := (theoryOf H V Y).LiesOn Z (ob E)

variable (pr w Z) in
def finite (E : (Y.all.axes H).Mod V) : ℝ := test pr (theoryOf H V Y) w Z euler (ob E)

variable (Z) in
structure IsBounded (a : ℝ) (t : (Y.all.axes H).Mod V → ℝ) : Prop where
  add ⦃A B C⦄ : IsExt A B C → LiesOn Z A → LiesOn Z B → LiesOn Z C → t B = t A + t C
  le ⦃E⦄ : LiesOn Z E → |t E| ≤ a * size ((convex P).polar H) E

theorem liesOn_iff {g : Deg H} (z : 0 ≤ g.1) {E : (Y.all.axes H).Mod V} : LiesOn g.1 E ↔ Large.Nil ((Y.all.cox H).form g) E.obj := (Y.all.cox H).liesOn_ord (g := g) z

variable (H V Y) in
theorem isTest_euler (Q) : (theoryOf H V Y).IsTest Q 1 euler := by
  refine ⟨fun A B C t _ _ _ => chi_additive _ _ 0 t, zero_le_one, fun {M} _ => ?_⟩
  rw [one_mul]
  exact (Frame.abs_chi_le_row (IsomorphismClass.out M) 0).trans ((row_le_size _ _).trans (size_polar _).le)

end

variable {K F F' : Type} [OpField K] [Algebra ℚ K] [OpField F] [Consts K F] [HasPoints K F] [OpField F'] [Consts K F'] [HasPoints K F'] {ρ : P' → P}
  {f : X.Hom X' (· ∘ ρ)} {c : Change X.k X.F K F} {c' : Change X'.k X'.F K F'} (e : f.Extends c c')

variable (ρ H H') in
structure SameDegrees : Prop where
  mem : H.1 ∘ ρ ∈ Deg H'
  ample : ∃ c > (0 : ℝ), IsConvex (H.1 ∘ ρ - c • H'.1)

abbrev pushforwardComplex (m : SameDegrees H H' ρ) : ((Summit.Model.Over.mk (X := X') K F' c').all.axes H').Mod V ⥤ ((Summit.Model.Over.mk (X := X) K F c).all.axes H).Mod V :=
  direct (A := (Summit.Model.Over.mk (X := X') K F' c').all.rich H') (e.isProper m.mem).axes m.ample

theorem LiesOn.push (m : SameDegrees H H' ρ) {D : P → ℝ} (mem : D ∈ Deg H) (z : 0 ≤ D) {E} (l : LiesOn (V := V) (D ∘ ρ) E) : LiesOn D ((pushforwardComplex e m).obj E) := by
  have z' : 0 ≤ (f.isPull.deg m.mem ⟨D, mem⟩).1 := fun _ => z _
  refine (liesOn_iff (g := ⟨D, mem⟩) z).2 (nil_direct _ _ rfl ?_ ((liesOn_iff z').1 l))
  exact (congrArg _ (ite_eq_left z)).trans (((e.map m.mem).alg_of (g := ⟨D, mem⟩) (Tests.Filtration.one _ z)).trans ((congrArg _ (map_one _)).trans (ite_eq_left z').symm))

end FormsAsCovers.Summit.Robustness
