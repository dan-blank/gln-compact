import GaussianModel.MaassForms.RichFields.SubfieldConstants
import GaussianModel.Foundations.Classes.LinearRelations
import GaussianModel.Foundations.Classes.Metric

namespace SteinbergRankThree.Separation.Formula
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {L : Lin} {T T' ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

def Gives (F : T → L.Sub ι) (G : T → L.Sub κ) : Prop := ∃ X : L.Sub (ι ⊕ κ), ∀ x, G x = X.relImage (F x)

namespace Gives
variable {F : T → L.Sub ι} {G : T → L.Sub κ} {H : T → L.Sub μ}

theorem trans : Gives F G → Gives G H → Gives F H := fun ⟨X, h⟩ ⟨Y, k⟩ => ⟨Y.relComp X, by simp [h, k]⟩
theorem prod {ν : Type} [Finite ν] {J : T → L.Sub ν} : Gives F G → Gives H J → Gives (fun x => (F x).prod (H x)) fun x => (G x).prod (J x) :=
  fun ⟨X, h⟩ ⟨Y, k⟩ => ⟨X.relProd Y, by simp [h, k]⟩

end Gives

variable {B : Set (T → L.Sub Unit)} {B' : Set (T' → L.Sub Unit)} {n m : ℕ} {f g : T → L.Sub Unit} {δ ε : ℝ}

variable [Tensor L]

end SteinbergRankThree.Separation.Formula
