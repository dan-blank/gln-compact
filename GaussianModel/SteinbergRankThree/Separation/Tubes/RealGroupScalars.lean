import GaussianModel.SteinbergRankThree.Separation.Rigidity.BoundedMatrices
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalPlaces
import GaussianModel.Foundations.Galois.CompactGroups.Main

noncomputable section
namespace SteinbergRankThree.Separation.Tubes
open Filter Topology Rigid GaussianFoundations.Ideles NumberField
open scoped MatrixGroups Pointwise

variable [Datum]

theorem commute_real {k : G} (h : G.realPart k = 1) (r) : Commute k (G.real r) := mul_inv_eq_iff_eq_mul.1 (by simpa [h] using G.conj_real k r)

end SteinbergRankThree.Separation.Tubes
