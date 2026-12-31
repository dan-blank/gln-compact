import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part31
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Multiplicative Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles
open ProPGrothendieck.CurveTowers.A.P (functionsByActingGroup continuous_hom_of_isOpen_ker transfer_eq_prod_of_section)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {G X Z : Type} [Group G]
def fkC [MulAction G X] (F : G → X → ℤ_[p]) : Prop := ∀ u v x, F (u * v) x = F u x + F v (u⁻¹ • x)
section
variable [MulAction G Z] {E : G → Z → ℤ_[p]} (h : fkC E)
include h
theorem cocycle_one_apply (z : Z) : E 1 z = 0 := by simpa using h 1 1 z
end
variable [TopologicalSpace G] [Pf G] {r : ℕ} {x : Fin (r + 2) → G} (fe : A.IsFreeProPOn₂ p x)
include fe
end ProPGrothendieck.CurveTowers.T.K
