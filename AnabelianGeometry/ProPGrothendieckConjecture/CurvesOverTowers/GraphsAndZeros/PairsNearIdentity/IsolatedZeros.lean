import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Graphs
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AllIsomorphisms.Lemmas.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.WildIndex.Main
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.FiniteKernel.Main
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.FiniteKernel.ReducedCurve
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SmallGroups.AbsoluteGroupNotSmall
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainStatements.GeometricIsomorphisms
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CharacterAndRepresentation
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.OrbitOfCusps
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.LocalExpansion.Main
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.RankBound.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.MatchingValues.Frames
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.PairsFixingZeros.PerturbedSheet
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.OneSide.Main
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.GaloisActionOnZeros.Main
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.ChangeOfCentre
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SheetValues.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace Topology
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {e : X.Au → ℤ_[p]} {d : SheetWithZero 2 X} {m μ : ℕ} {E : Fin m → X.Au → ℤ_[p]} {Φ : Fin m → ℕ → ℂ_[p]} {Q : Subgroup X.Au}
theorem zero_family_single {k} {d : Fin k → SheetWithZero 2 X} {μ} (h : HasZerosOfExactOrders A e d μ) (i) : HasZerosOfExactOrders A e ![d i] ![μ i] := fun j => by
  obtain rfl := Subsingleton.elim j 0
  exact ⟨(h i).1, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
variable (hp : p ≠ 2)
include hp
theorem Vo_iff_forall_dv_eq_zero {ψ} (L : IsFormSeriesOnSheet A e d ψ) : FormVanishesToOrder A e d μ ↔ ∀ j < μ, dv ψ d.z j = 0 := ⟨fun h => h ψ L, fun h _ l => (localForm_unique hp L l).2 ▸ h⟩
theorem dv_eq_zero_and_ne_zero_of_Zm (h : HasZerosOfExactOrders A e ![d] ![μ]) : (∀ j < μ, dv d.φ d.z j = 0) ∧ dv d.φ d.z μ ≠ 0 :=
  have ⟨_, L, _, a, b⟩ := (h 0).1
  ⟨a _ L, fun q => b ((Vo_iff_forall_dv_eq_zero hp L).2 fun j l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (a _ L j) fun e => e ▸ q)⟩
end ProPGrothendieck.CurvesOverTowers
