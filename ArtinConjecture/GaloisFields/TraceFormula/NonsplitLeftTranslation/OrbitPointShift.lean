import ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.FourierInversion
import ArtinConjecture.GaloisFields.TraceFormula.NonsplitLeftTranslation.StabiliserCriterion
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LeftColumnCoordinates
open ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

theorem act_lowshift {n : ℕ} (M L : Matrix (Fin n) (Fin n) Q.x.K) (hLL : L * L = 0) (hLM : L * M = 0)
    (hML : M * Q.entrywiseConjugate L = 0) (hLb : L * Q.entrywiseConjugate L = 0) :
    Q.act (1 + M) (1 + L) = 1 + M + (Q.entrywiseConjugate L - L) := by
  unfold QL.act
  have hinv : (1 + L)⁻¹ = 1 - L := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hLL]; abel
  rw [hinv, barM_add, barM_one]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, hLM, hML, hLb,
    Matrix.zero_mul]
  abel

end ArtinGaloisProofs.LeftColumnCoordinates
