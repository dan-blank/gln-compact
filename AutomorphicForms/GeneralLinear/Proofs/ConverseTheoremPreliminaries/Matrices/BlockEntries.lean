import AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerSumBounds
import AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.Convergence
import AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.ColumnEntries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanIwasawaBlocks
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem lastRow_eq_val_last₂ {R : Type} [CommRing R] {m : ℕ} (g : GL (Fin (m + 1)) R) : lastRow₄ g = g.val (Fin.last m) := by
  simp only [lastRow₄, lastEntry]
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp
  · intro b _ hb
    have : b.val ≠ m := fun e => hb (Fin.ext (by rw [Fin.val_last]; exact e))
    simp [this]
  · simp

end GeneralLinearForms.Proofs₂.ArchimedeanIwasawaBlocks
