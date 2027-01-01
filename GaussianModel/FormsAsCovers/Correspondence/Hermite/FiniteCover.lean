import GaussianModel.FormsAsCovers.Correspondence.Hermite.NoSmallElements
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.Index
import GaussianModel.Foundations.RiemannHypothesisAndCodes
import GaussianModel.Foundations.Galois.Main
import GaussianModel.Foundations.Integers.Main
import GaussianModel.Foundations.LargeExtensions.Splitting.Completion
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace FormsAsCovers.Close.Hermite
open GaussianFoundations Filter Topology FormsAsCovers.Close.Span
open GaussianFoundations.Ideles (DegOne)
open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] {Y Z : Flow} {R : Recurrence F} {Fr : DegOne F → Z} {ε : ℝ} {A B : Set Z}

def ker (π : Z.Hom Y) : Subgroup Z := π.1.1.ker

@[simp] theorem mem_ker {π : Z.Hom Y} {z} : z ∈ ker π ↔ π z = 1 := .rfl

instance (π : Z.Hom Y) : (ker π).Normal := π.1.1.normal_ker

theorem pos_of_ker {π : Z.Hom Y} {z} (h : z ∈ ker π) : Z.pos z = 0 := by rw [← π.pos_map, mem_ker.1 h, Y.pos_one]

variable (R) (c : IsChebotarev Fr)
include c

end FormsAsCovers.Close.Hermite
