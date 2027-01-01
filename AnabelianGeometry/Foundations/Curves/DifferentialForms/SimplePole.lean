import Mathlib
import AnabelianGeometry.Foundations.Curves.ReducedDivisors.LaurentOrder
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.PointInjectivity
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerExistence
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.ContinuousDeckTransformation
import AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import AnabelianGeometry.Foundations.WildCovers.NonTorsion.LocalData
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

section
open Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem inL_mono_divisor₂ {D D' : HDiv k F} (h : D ≤ D') {f : F} (hf : InL D f) : InL D' f := by
  intro V t ht
  refine (hf V t ht).trans ?_
  exact (zpow_le_zpow_iff_of_ne_zero_of_lt_one (Voc_unif_ne_zero V ht) ht.1).2 (by have := h V; omega)

theorem riemannRochSpace_mono₄ {D D' : HDiv k F} (h : D ≤ D') : LSp D ≤ LSp D' :=
  Submodule.span_mono fun _ hf => inL_mono_divisor₂ h hf

variable [IsAlgClosed k]

end

end G
end PadicSections
