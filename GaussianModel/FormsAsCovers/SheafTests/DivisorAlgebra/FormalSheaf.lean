import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.CompletionAction
import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.StructureSheaf
import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.Main
import GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.Restrictions

noncomputable section
namespace FormsAsCovers.Tests.Filtration
open Grand Grand.GradedComplexes RamanujanBound RamanujanBound.Axes CategoryTheory Limits
open RamanujanBound.Descent (cone coneCongr)
open scoped ENNReal

variable {P A Λ M : Type} [Ring A] {Y : Space P} {d : ℕ} {F : Filtration Y d A} [Ring Λ] [AddCommGroup M] [Module Λ M] [Module A M] [SMulCommClass A Λ M]
  {z : P → ℝ} (W : F.Mod Λ M) (h : F.Vanishes z) {H : Y.Convex} {D D' E : Layer z H} {g g' g'' : Y.under H}

abbrev Layer.To (D E : Layer z H) (g g' : Y.under H) : Prop := g.1 ≤ g' ∧ g.1 - D.g ≤ g' - E.g

namespace Mod

def quotMap (l : D.To E g g') (a : Y.under H) : W.Quot D (a + g) →ₗ[Λ] W.Quot E (a + g') :=
  Submodule.mapQ _ _ (Submodule.inclusion (W.mono (add_le_add le_rfl l.1))) fun _ m => W.mono (by simpa [add_sub_assoc] using l.2) m

omit [SMulCommClass A Λ M] in
variable {W} in
theorem Has.map {a} {x : W.Quot D (a + g)} {v} (k : W.Has D x v) (l : D.To E g g') : W.Has E (W.quotMap l a x) v := by obtain ⟨m, rfl⟩ := k; exact ⟨_, rfl⟩

structure ExactCoefficientFunctor (z : P → ℝ) (H : Y.Convex) (R : Type) [Ring R] [BigLength R] where
  Q : ObjectProperty (ModuleCat.{0} Λ)
  [serre : Q.IsSerreClass]
  mem (D : Layer z H) (a) : Q (.of Λ (W.Quot D a))
  Φ : Q.FullSubcategory ⥤ ModuleCat.{0} R
  [additive : Φ.Additive]
  [left : PreservesFiniteLimits Φ]
  [right : PreservesFiniteColimits Φ]
  ne_top (X) : elen (Φ.obj X) ≠ ∞

namespace ExactCoefficientFunctor
attribute [instance] serre additive left right
variable {W} {R : Type} [Ring R] [BigLength R] (V : W.ExactCoefficientFunctor z H R)

abbrev mod (D : Layer z H) : GrMod (h.hat.deg H) (ModuleCat.{0} R) := (Transport.inside V.Q (W.layer h D) (V.mem D)).map V.Φ

abbrev obj (D : Layer z H) (g : Y.under H) : (h.hat.axes H).Large R := ((h.hat.axes H).of R).obj ((V.mod h D).twist g)

theorem good (D : Layer z H) (a : g.1 ∈ Y.Convex) (b : g.1 - D.g ∈ Y.Convex) : ∀ n : ℕ, (h.hat.axes H).Good (V.mod h D) (g + n • (h.hat.axes H).h) :=
  good_transfer (M := Transport.inside V.Q (W.layer h D) (V.mem D)) (U := V.Q.ι) (W.good_layer h D a b) V.Φ

def finite (D : Layer z H) (g : Y.under H) : (h.hat.axes H).Mod R := ⟨V.obj h D g, by
  obtain ⟨c, a, b⟩ := D.g.2
  have := V.good h D (g := c • Y.polar H) (by convert Y.Convex.smul_mem (r := 1 / 2) (by simp) (add_mem a b) using 1; change c • H.1 = _; module) b
  exact (KeepsFin.fin (F := (h.hat.axes H).twist R g) (fin_of_good fun n => ⟨this n, V.ne_top _⟩)).of_iso (((h.hat.axes H).twistOf R g).app _)⟩

open Cox

end ExactCoefficientFunctor

end Mod
end FormsAsCovers.Tests.Filtration
