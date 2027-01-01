import AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import AnabelianGeometry.Foundations.Valuations.OrderBounds.AtPoint
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs
import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.OrderAtPlace
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.ZerosAndPoles

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots B HR OrderBoundAtPoint RamifiedWittVectors AffineCurveCorrespondences

section
variable {ka L : Type} [Field ka] [Field L] [Algebra ka L]

theorem isDivOf_functionDivisor_of_ne_zero (hL : B.IsFunField ka L) {s : L} (hs : s ≠ 0) : B.IsDivOf ka L s (dvF ka s) := by
  have hex : ∃ D : B.HDiv ka L, B.IsDivOf ka L s D := CapCntZ.div_exists hL hs
  unfold dvF
  rw [dif_pos hex]
  exact hex.choose_spec

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
