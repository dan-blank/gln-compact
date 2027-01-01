import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.DerivativeWords
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.AdelicCubeMeans
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.SquareZeroMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (nm)
namespace RootExchange₄
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem commute_archEmbedding {κ : G k n} (h : glInfiniteComponent κ = 1) (y) : κ * jE y = jE y * κ := by
  have C := adelicAnalysis_aux_three_holds k n
  exact C.ext _ _ (by simp [h]) fun v => by simp [(C.jE y).2]

variable [AdeleTopologyProperties k] {N t : (Ad k)ˣ} {φ : AdelicBoundedContinuous k (m + 1)}
theorem one_add_le {K : Type} [NormedField K] [IsUltrametricDist K] {Z : Matrix (Fin n) (Fin n) K} {β : ℝ} (h1 : 1 ≤ β) (h : ∀ a b, ‖Z a b‖ ≤ β) (a b) : ‖(1 + Z) a b‖ ≤ β := by
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (h a b))
  rw [one_apply]; split_ifs <;> simp [h1, zero_le_one.trans h1]

variable {L : AdelicBoundedContinuous k (m + 1) →L[ℂ] ℂ} {q : ℕ} {w : Fin n → Ad k}

end RootExchange₄
end GeneralLinearForms.Growth
