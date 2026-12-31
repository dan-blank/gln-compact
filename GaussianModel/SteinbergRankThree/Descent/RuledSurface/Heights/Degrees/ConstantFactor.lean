import GaussianModel.RankTwo.BaseChange.Slopes.Cost

namespace SteinbergRankThree.Descent.Heights
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Slopes
variable {Ω Ω' : Lin} {ι : Type} [Finite ι] {X Y : Ω.Sub ι} {C E : Ω.Sub Unit} {u v m : ℝ}

def pullClass (φ : Hom Ω Ω') (P : Class Ω') : Class Ω where
  Mem X := P (φ X)
  top := by simp
  inf x y := by simpa only [Hom.map_inf] using P.inf x y
  map x := by simpa only [Hom.map_map] using P.map x
  comap x := by simpa only [Hom.map_comap] using P.comap x

@[simp] theorem pullClass_apply {φ : Hom Ω Ω'} {P : Class Ω'} : pullClass φ P X ↔ P (φ X) := .rfl

variable [Tensor Ω]

end SteinbergRankThree.Descent.Heights
