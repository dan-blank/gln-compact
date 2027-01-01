import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.RowEigenfunctionals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (nm)
namespace RootExchange₄
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}

structure Row (n q : ℕ) (B : AdelicBoundedContinuous k (m + 1) →L[ℂ] AdelicBoundedContinuous k (m + 1)) : Prop where
  nrm : ∀ φ, ‖B φ‖ ≤ ‖φ‖
  rt : ∀ y φ g, B (RightTranslationOperator₂ y φ) g = B φ (g * y)
  per : ∀ φ : AdelicBoundedContinuous k (m + 1), IsInvariantRationalUnipotentFromRow (m + 1) φ → ∀ (ξ : Fin n → k) g, B φ (el (rw q (ra ξ)) * g) = B φ g
variable {B : AdelicBoundedContinuous k (m + 1) →L[ℂ] AdelicBoundedContinuous k (m + 1)} {q : ℕ}

omit [AdeleTopologyProperties k] in
theorem psi_neg (x : Ad k) : psi (-x) = conj (psi x) := by
  have P := adelic_analysis_additive_character k
  have : psi x * psi (-x) = 1 := by rw [← P.1, add_neg_cancel, ← map_zero (algebraMap k (Ad k)), P.2.2.2.1]
  rw [eq_inv_of_mul_eq_one_right this, inv_eq_conj (P.2.1 x)]
theorem Row.cp (R : Row n q B) (hq : n ≤ q) {φ : AdelicBoundedContinuous k (m + 1)} (h : IsInvariantRationalUnipotentFromRow (m + 1) φ) (g) :
    Continuous (fun x : Fin n → Ad k => B φ (el (rw q x) * g)) ∧ Per fun x : Fin n → Ad k => B φ (el (rw q x) * g) :=
  ⟨(B φ).continuous.comp ((rw_cont hq).mul continuous_const), fun ξ x => by simp only [rw_add hq, mul_assoc, R.per φ h]⟩
omit [AdeleTopologyProperties k] in
theorem up_rw' (hq : n ≤ q) (h : n ≤ m + 1) (g : G k n) (x) : up h g * el (rw q x) = el (rw q (x ᵥ* g.inv)) * up h g := by
  rw [← up_rw hq, vecMul_vecMul, g.inv_val, vecMul_one]

structure HeisenbergExchange (n q : ℕ) (B : AdelicBoundedContinuous k (m + 1) →L[ℂ] AdelicBoundedContinuous k (m + 1)) : Prop extends Row n q B where
  per' : ∀ φ : AdelicBoundedContinuous k (m + 1), IsInvariantRationalUnipotentFromRow (m + 1) φ → ∀ (ξ : Fin n → k) g, B φ (el (cl (q + 1) (ra ξ)) * g) = B φ g
  hei : ∀ φ : AdelicBoundedContinuous k (m + 1), IsInvariantRationalUnipotentFromRow (m + 1) φ → ∀ (x z : Fin n → Ad k) g, B φ (el (rw q x) * (el (cl (q + 1) z) * g)) = psi (x ⬝ᵥ z) * B φ (el (cl (q + 1) z) * (el (rw q x) * g))

end RootExchange₄
end GeneralLinearForms.Growth
