import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.ConverseData.PartsOnAndOff
import AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.LevelDecomposition
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.MirabolicTranslates.CongruenceConjugation
import AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.Strong
import AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.CompactBoxes

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseWeightClass
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient (cS_spec)
open GeneralLinearForms.Proofs₂.FiniteWhittakerFunction (cS_mul cS_on)

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem uni_cS (B : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) {y : G k n} (hy : Uni y) : Uni (cS S y) := by
  intro a b hab
  have e0 : ∀ (R : Type) [CommRing R], ((1 : GL (Fin n) R).val a b) = if a = b then 1 else 0 := fun R _ => by rw [Units.val_one, one_apply]
  refine B.ext _ _ ?_ fun w => ?_
  · have : pinf ((cS S y).val a b) = (glInfiniteComponent (cS S y)).val a b := rfl
    rw [this, (cS_spec hc S y).1, e0]; split_ifs <;> simp
  · have : pv w ((cS S y).val a b) = (gv w (cS S y)).val a b := rfl
    rw [this, (cS_spec hc S y).2]
    by_cases hw : w ∈ S
    · rw [if_pos hw]
      show pv w (y.val a b) = _
      rw [hy a b hab]
    · rw [if_neg hw, e0]; split_ifs <;> simp

end GeneralLinearForms.Proofs₂.ConverseWeightClass
