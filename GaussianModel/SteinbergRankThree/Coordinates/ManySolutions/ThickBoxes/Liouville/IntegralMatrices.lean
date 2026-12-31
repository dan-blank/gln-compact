import GaussianModel.Foundations.Sheaves.Main
import GaussianModel.Foundations.Sheaves.Reduction.Main
import GaussianModel.Foundations.Sheaves.Reduction.Maps
import GaussianModel.MaassForms.AdicConstants.BoundedMatrices
import GaussianModel.MaassForms.AdicConstants.LargeMatrices.Basic
import GaussianModel.Foundations.Ideles.Defs

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Thick.Liouville
open Filter GaussianFoundations GaussianFoundations.Ideles Maass Maass.Adic NumberField Real Lin.Sub
open Fintype (card)

variable {τ : Scale} {L : Lin} [World L] {F : Type} [Field F] [NumberField F] {J : τ → Type} (𝓦 : Wide τ F L) (R : Chart J)
  {a b : ∀ i, Matrix (J i) (J i) (𝓞 F)} {v : Place F} {δ : ℝ}

def Small (a : ∀ i, Matrix (J i) (J i) (𝓞 F)) : Prop := Adic.Admissible fun i => (a i).map (algebraMap _ F)

def oper (a : ∀ i, Matrix (J i) (J i) (𝓞 F)) : L.Map Unit Unit := 𝓦.act (R.kernel fun i => (a i).map (algebraMap _ F))

@[simp] theorem oper_zero : oper 𝓦 R 0 = 0 := by simp [oper]

theorem Small.add (h : Small a) (k : Small b) : Small (a + b) := (Adic.Admissible.add h k).congr (.of_forall fun _ => rfl)

theorem Small.sub (h : Small a) (k : Small b) : Small (a - b) := (Adic.Admissible.sub h k).congr (.of_forall fun _ => rfl)

variable [∀ i, DecidableEq (J i)]

variable (F) in
def proj (s : ∀ i, Finset (J i)) (i : τ) : Matrix (J i) (J i) (𝓞 F) := .diagonal fun u => if u ∈ s i then 1 else 0

theorem below_proj (s : ∀ i, Finset (J i)) : Below (fun i => (proj F s i).map (algebraMap _ F)) 0 :=
  .of_zero_one fun i u u' => by simp only [Matrix.map_apply, proj, Matrix.diagonal_apply]; split_ifs <;> simp

theorem Small.proj (s : ∀ i, Finset (J i)) : Small (proj F s) := (below_proj s).admissible

variable [∀ i, Fintype (J i)] (poly : τ.Poly fun i => card (J i))

include poly in
theorem Small.mul (h : Small a) (k : Small b) : Small (a * b) := (Adic.Admissible.mul h k poly).congr (.of_forall fun _ => Matrix.map_mul.symm)

end SteinbergRankThree.Coordinates.Many.Thick.Liouville
