import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.ConstantExtension
import GaussianModel.RankTwo.BaseChange.Values.Presentation
import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.FiniteLevels
import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.NefCriterion
import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.FlatExtensions

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Hodge Filter

variable [Datum] {A : Base 𝔾} {B C M N : A.Over} {I : Type}

variable (A) in
structure Kind where
  space (B : A.Over) : Submodule ℝ B.SurfaceClass
  isTrue {B : A.Over} {y} : y ∈ space B → B.IsTrue y
  cl_mem {B C : A.Over} (f : B.Hom C) {y} : y ∈ space B → f.cl y ∈ space C
  proj_mem {B C : A.Over} (f : B.Hom C) {y} : y ∈ space C → f.proj y ∈ space B

theorem Over.Hom.injective (f : B.Hom C) : Function.Injective f.cl := Function.LeftInverse.injective f.proj_cl

end SteinbergRankThree.Descent.Base
