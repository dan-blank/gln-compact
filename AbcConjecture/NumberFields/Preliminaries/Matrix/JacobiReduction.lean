module

public import AbcConjecture.NumberFields.Preliminaries.Matrix.JacobiReduced
public import AbelianVarieties.ThetaHeight.JacobiReduction


@[expose] public section

noncomputable section

namespace AbcNumberFields.Preliminaries₃

open Matrix

theorem exists_jacobiReduced {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ JacobiReduced (intCongr U Y) :=
  ThetaHeightTheory.Fresh.jacobi_holds g Y hY

end AbcNumberFields.Preliminaries₃
