module
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Presentation
public import AbcConjecture.NumberFields.Preliminaries.SpreadingOut.IntegralChart
public import AbcConjecture.NumberFields.Preliminaries.Fibre.EtaleNormal
public import AbcConjecture.NumberFields.Preliminaries.Smooth.JacobianCharts
public import AbcConjecture.NumberFields.Preliminaries.Smooth.PrincipalCover

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

namespace ThetaPresentation

variable (P : ThetaPresentation g M)

abbrev quot : Type := MvPolynomial P.Index ℤ ⧸ P.ideal

theorem mem_ideal_iff (G : MvPolynomial P.Index ℤ) : G ∈ P.ideal ↔ aeval P.allGen G = 0 :=
  RingHom.mem_ker

end ThetaPresentation

end AbcNumberFields.ThetaHeights
