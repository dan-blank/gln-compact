import AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition)
section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} (L : Lo p n) {B D E : Type} [Group B] [TopologicalSpace B] [Group D] [TopologicalSpace D] [Group E] [TopologicalSpace E]
def Lo.K (a : Fin n → ℤ_[p]) : Set L.E := L.N.j '' closure (Subgroup.normalClosure (Set.range fun i => L.N.S.c i (ofAdd (a i))) : Set L.P)
end
end ProPGrothendieck.OrbifoldSurfaceGroup
