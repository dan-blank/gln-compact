import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.ReductionModP

namespace AbsoluteGrothendieck.SecondMomentDistributions.RadonBound
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def functionalCompComap {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (nub : LocallyConstant A (ZMod p) →+ ZMod p) (T : C(A, B)) :
    LocallyConstant B (ZMod p) →+ ZMod p :=
  nub.comp (LocallyConstant.comapₗ (ZMod p) T).toAddMonoidHom

@[simp] theorem functionalCompComap_apply {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (nub : LocallyConstant A (ZMod p) →+ ZMod p) (T : C(A, B)) (g : LocallyConstant B (ZMod p)) :
    functionalCompComap p nub T g = nub (g.comap T) := rfl

end
end AbsoluteGrothendieck.SecondMomentDistributions.RadonBound
