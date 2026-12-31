import GaussianModel.SteinbergRankThree.Descent.BaseChange.Classes
import GaussianModel.SteinbergRankThree.Descent.BaseChange.GroundFieldComparison

noncomputable section

namespace SteinbergRankThree.Descent.Base.Over
open GaussianFoundations GaussianFoundations.Galois Maass

variable {G : HaarGroup} {A : Base G} {B C : A.Over}

variable (B) in
abbrev trans (C : B.toBase.Over) : A.Over where
  toBase := C.toBase
  base := C.base.comp B.base
  ground := C.ground.comp B.ground B.bound_eq.le (one_mul 1).symm
  ground_const X := (congrArg (C.ground.emb ·) (B.ground_const X)).trans (C.ground_const _)
  frames_eq := C.frames_eq.trans ((congrArg _ B.frames_eq).trans (Set.image_image ..))
  bound_eq := C.bound_eq.trans B.bound_eq
  nhd_eq := C.nhd_eq.trans B.nhd_eq

end SteinbergRankThree.Descent.Base.Over
