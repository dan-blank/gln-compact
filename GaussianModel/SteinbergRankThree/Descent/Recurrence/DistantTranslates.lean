import GaussianModel.SteinbergRankThree.Descent.BaseChange.Model
import GaussianModel.SteinbergRankThree.Shimura.FrobeniusFlow

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter

namespace Descent.Base

variable {G : HaarGroup} (A : Base G) {ι : Type} [Finite ι] {X : A.Ω.Sub ι}

def down (X : A.Ω.Sub ι) : A.k.Sub ι := A.const.invOn X

@[simp] theorem down_const (X : A.k.Sub ι) : A.down (A.const X) = X := by simp [down]

variable {A}

variable (B : A.Over) {T T' : Frame A.Ω G A.P} {ψ : Profile G}

end Descent.Base

variable {Z : Flow} {K F : Lin} [Tensor K] [Tensor F] {ι : Type} [Finite ι]

variable [Datum] {W : Weil Z}

end SteinbergRankThree
