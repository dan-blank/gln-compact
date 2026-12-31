import ZilberPink.Siegel.HeightBound.EquationStatements
import ZilberPink.Siegel.AuxiliaryFunction.Steps.Part05

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.HeightFractionEquations
open SiegelZilberPink.ScaleAuxiliaryFunction MvPolynomial Filter Topology

theorem ps_prod {σ ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : ∀ i, PS (f i) D B) :
    PS (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PS.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm, pow_succ']
    exact (h a).mul ih

def intPolyToOptionComplexPoly (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →+* MvPolynomial (Option (Fin n)) ℂ :=
  (MvPolynomial.map (Int.castRingHom ℂ)).comp (rename (finSuccEquiv n)).toRingHom
theorem intPolyToOptionComplexPoly_injective (n : ℕ) : Function.Injective (intPolyToOptionComplexPoly n) :=
  (map_injective _ Int.cast_injective).comp (rename_injective _ (finSuccEquiv n).injective)
theorem eval_intPolyToOptionComplexPoly {n : ℕ} (t : Fin (n + 1) → ℂ) : (eval (cw t)).comp (intPolyToOptionComplexPoly n) = intPolyEval t :=
  ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [intPolyToOptionComplexPoly, cw]

end SiegelZilberPink.SiegelHeightBound.HeightFractionEquations
