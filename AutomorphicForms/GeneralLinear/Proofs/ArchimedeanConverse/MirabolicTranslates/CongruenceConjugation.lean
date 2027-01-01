import AutomorphicForms.GeneralLinear.ArchimedeanConverse.FiniteFunctionalEquation
import AutomorphicForms.GeneralLinear.ArchimedeanParameters.RamifiedTwist
import AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckePolynomials
import AutomorphicForms.GeneralLinear.SatakeSystems.SatakeHeights
import AutomorphicForms.GeneralLinear.ArchimedeanConverse.Gluing
import AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.MirabolicInvariance
import AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.DualWeight

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation GeneralLinearForms.Proofs₂.MirabolicTowerConvergence GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem fb {α ι : Type} [Fintype ι] (T : Finset α) (f : α → ι → ℝ) (h0 : ∀ v i, 0 ≤ f v i) : ∃ D : ℝ, 0 ≤ D ∧ ∀ v ∈ T, ∀ i, f v i ≤ D :=
  ⟨∑ v ∈ T, ∑ i, f v i, Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => h0 v i, fun v hv i =>
    le_trans (Finset.single_le_sum (f := fun i => f v i) (fun i _ => h0 v i) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun v => ∑ i, f v i) (fun v _ => Finset.sum_nonneg fun i _ => h0 v i) hv)⟩

theorem lastRow_mul₃ {R : Type} [CommRing R] (x y : GL (Fin m) R) (i : Fin m) : RankinSelbergDefinitions.lastRow₄ (x * y) i = ∑ j, RankinSelbergDefinitions.lastRow₄ x j * y.val j i := by
  simp only [lastRow_apply₃, Units.val_mul, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

theorem localComponent_lastRow (v : Pl k) (h : G k m) (i : Fin m) : pv v (RankinSelbergDefinitions.lastRow₄ h i) = RankinSelbergDefinitions.lastRow₄ (gv v h) i := by
  rw [lastRow_apply₃, lastRow_apply₃, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rfl
  · simp

theorem near_of (T : Finset (Pl k)) (M : (Ad k)ˣ) (y : G k n) (h1 : glInfiniteComponent y = 1) (h2 : IsTrivialOff (↑T) y) (h3 : Cong T M y) : Near (↑T) 0 M y := by
  refine ⟨by rw [h1]; simp, h2, fun v => ?_⟩
  by_cases hv : v ∈ T
  · exact h3 v hv
  · rw [h2 v hv]
    exact ⟨one_mem _, fun a b => by simp⟩

end GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates
