import AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.AbelianQuotient.Main
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PowerSeriesRing
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.ValuesOnGenerators
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Invariants.Main
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CharacterExtension.Main
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.SurjectiveRationalPart
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.WeightsPermuted
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.FrattiniOpen
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.FourierInversion
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.FiniteOrderValues
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.TorsionFreeOnHomology
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CyclotomicCharacter.SubPadicFields
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.GramDeterminant
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.GeneratedRelation
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocyclePairs.IndependentForms
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocyclePairs.Coefficients
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.Normaliser
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.FiniteSetOrbit
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.ContinuousAutomorphisms
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.MovedCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.ActionNearIdentity
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniLayer.RankOneFiniteOrder
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.DualBasis
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.AdditiveOnSubgroup
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.Frame
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.DualNumbers.FirstOrderVanishing
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearTrace.TraceInvariance
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenSubgroupIntegralElement
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.FamilyTower
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.InnerModuloSubgroup
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.FaithfulFrame
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PowerSeriesTranslation
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocycleChart.UniformCoefficient
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ExactCase
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Weights.Weights
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.InertiaCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.Assembly

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology
open IsLocalRing
variable {p : ℕ} [Fact p.Prime]
theorem c2_wt (n : ℕ) (S : Set (Fin n → ℕ)) (h : S.Nonempty) : ∃ k : Fin n → ℕ, (∀ i, i.1 = 0 → k i = 0) ∧ ∃ c ∈ S, ∀ d ∈ S, ∑ i, p ^ k i * d i ≤ ∑ i, p ^ k i * c i → d = c := by
  induction n with
  | zero => exact ⟨0, (·.elim0), h.imp fun c m => ⟨m, fun _ _ _ => Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    obtain ⟨w, -, c, m', k⟩ := ih (Fin.tail '' S) (h.image _)
    obtain ⟨c, ⟨m, rfl⟩, l⟩ := (measure fun d : Fin (n + 1) → ℕ => d 0).wf.has_min {d ∈ S | Fin.tail d = c} m'
    refine ⟨Fin.cons 0 fun i => c 0 + w i, fun i => i.cases (by simp) fun i => by simp, c, m, fun d a b => ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_zero, one_mul, pow_add, mul_assoc, ← Finset.mul_sum] at b
    have := Nat.lt_pow_self (n := c 0) (Fact.out : p.Prime).one_lt
    have e := k _ ⟨d, a, rfl⟩ (show ∑ i, p ^ w i * d i.succ ≤ ∑ i, p ^ w i * c i.succ by nlinarith)
    have e' : ∀ i : Fin n, d i.succ = c i.succ := congrFun e
    simp only [e'] at b
    have : ¬ d 0 < c 0 := l d ⟨a, e⟩
    exact funext fun i => i.cases (by omega) e'
end ProPGrothendieck.PowerSeriesLayers
