import GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.Tower.RandomDivisor
import GaussianModel.SteinbergRankThree.Frames.Conjugates
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.RationalFieldWeights
import GaussianModel.SteinbergRankThree.Frames.Degrees.Basic

noncomputable section

namespace SteinbergRankThree.Pads
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Real Finset Surface

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] (R : v.Setting Φ) {A : Ω.Sub Unit} {ε w d d' : ℝ} {s : Finset Φ} {α : Profile G}

def conj (φ : Φ) : fullSystems R.field →* fullSystems R.field where
  toFun X := ⟨R.conj φ X, conj_full R X.2 φ⟩
  map_one' := Subtype.ext (R.conj_one φ)
  map_mul' X Y := Subtype.ext (R.conj_mul φ (over_of_full X.2 _) (over_of_full Y.2 _))

def level (X : fullSystems R.field) (w : ℝ) : fullSystems R.field := conj R (R.Fr (log w)) X

variable {R} {X Y : fullSystems R.field}

@[simp] theorem level_one : level R X 1 = X := Subtype.ext (by simpa [level, conj] using R.one_conj (over_of_full X.2 _))

variable [v.Pointed]

end SteinbergRankThree.Pads
