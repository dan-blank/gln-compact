import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.OrderAtPlace
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import AnabelianGeometry.Foundations.Valuations.OrderBounds.AtPoint
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

structure GeometricCurveData (ka K k L : Type) [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra k L] where
  (φ : L →ₐ[k] L) (fr : B.HPlace k L → B.HPlace k L) (bl : B.HPlace k L → B.HPlace ka K) (K0 : B.HDiv k L) (om : (B.HPlace k L → L) →ₗ[k] k) (C : L →ₗ[k] L)
section
variable {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra ka k] [Algebra k L] [Algebra K L] (c : GeometricCurveData ka K k L)
def vl (x : B.HPlace k L) (f : L) : k := Classical.epsilon fun a => x.1.valuation (f - algebraMap k L a) < 1
end
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
