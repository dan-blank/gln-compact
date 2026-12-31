import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.WeightExistence
import Mathlib.NumberTheory.Multiplicity
import Mathlib.GroupTheory.FiniteAbelian.Duality
import AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.PowerSeriesStatements
import AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.PlacesStatements
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.Counting.OrdersAtPrimes

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open ProPGrothendieck.RestrictedRamification ProPGrothendieck.RestrictedRamification.B Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]
theorem a1_w0 {x : ℚ_[p]} : (Submodule.Quotient.mk x : PadicQuotientModule p) = 0 ↔ ‖x‖ ≤ 1 := (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_one.trans ⟨fun ⟨a, e⟩ => e ▸ a.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩)
instance discreteTopology_twistedRankTarget : DiscreteTopology (PadicQuotientModule p) := QuotientAddGroup.discreteTopology (by
  convert IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero using 1
  exact Set.ext fun x => (Submodule.Quotient.mk_eq_zero _).symm.trans (a1_w0.trans mem_closedBall_zero_iff.symm))
instance a1_cs : ContinuousConstSMul ℤ_[p] (PadicQuotientModule p) := ⟨fun _ => continuous_of_discreteTopology⟩
variable {G : Type} [Group G] [TopologicalSpace G] {η : G → ℤ_[p]}
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
