import GaussianModel.RankTwo.SecondReduction.Eigenvalues.EigenvalueTheorem
import GaussianModel.RankTwo.Foundations.LatticeBases.Operators

noncomputable section
namespace SteinbergRankThree.Gauss.MatrixValuedPoint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField RankTwoForms.Eigen
open scoped ENNReal

variable {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

section
variable {L L' : Lin} [Ranked L'] [Complete L'] {φ : OpHom L L'} {Z : L.Sub ι} {Z' : L.Sub κ}

variable (φ) in
def push (Z : L.Sub ι) : L'.Sub ι := sSup {Y | ∃ (μ : Type) (_ : Finite μ) (a : L.Map μ ι) (b : _), φ.Rel a b ∧ (∀ v, a v ∈ Z) ∧ b.range = Y}

theorem push_le {Y} (h : ∀ (μ : Type) [Finite μ] (a : L.Map μ ι) b, φ.Rel a b → (∀ v, a v ∈ Z) → ∀ v, b v ∈ Y) : push φ Z ≤ Y :=
  sSup_le <| by
    rintro _ ⟨μ, _, a, b, r, m, rfl⟩ _ n
    obtain ⟨v, -, rfl⟩ := Lin.Map.mem_image.1 n
    exact h μ a b r m v

@[simp] theorem push_bot : push φ (⊥ : L.Sub ι) = ⊥ := bot_unique <| push_le fun μ _ a b r h v => by
  obtain rfl : a = 0 := Lin.Map.ext fun v => by simpa using h v
  simp [φ.unique r .zero]

end

variable {E : Lin} [Tensor E] [ValuedField E] {R S : Set Site} (z : Eigenvalue E R) {Z C : E.Sub ι} {g : Equiv.Perm Site}

end SteinbergRankThree.Gauss.MatrixValuedPoint
