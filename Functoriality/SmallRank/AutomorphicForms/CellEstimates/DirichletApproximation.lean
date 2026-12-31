import Functoriality.SmallRank.AutomorphicForms.CellEstimates.Statement
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
section
open Matrix
noncomputable section
namespace CellEstimates

def Bd {m k : Type} (A : Matrix m k ℝ) (x : ℝ) : Prop := ∀ i j, |A i j| ≤ x

section
variable {m k l : Type}
theorem Bd.mono {A : Matrix m k ℝ} {x y : ℝ} (h : Bd A x) (hxy : x ≤ y) : Bd A y :=
  fun i j => (h i j).trans hxy
theorem Bd.transpose {A : Matrix m k ℝ} {x : ℝ} (h : Bd A x) : Bd Aᵀ x := fun i j => h j i
theorem Bd.mul [Fintype k] {A : Matrix m k ℝ} {B : Matrix k l ℝ} {x y : ℝ} (hA : Bd A x)
    (hB : Bd B y) : Bd (A * B) (Fintype.card k * x * y) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ t ∈ (Finset.univ : Finset k), |A i t * B t j| ≤ x * y := fun t _ => by
    rw [abs_mul]
    exact mul_le_mul (hA i t) (hB t j) (abs_nonneg _) ((abs_nonneg _).trans (hA i t))
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp [mul_assoc]
theorem Bd.mulVec [Fintype k] {A : Matrix m k ℝ} {z : k → ℝ} {x y : ℝ} (hA : Bd A x)
    (hz : ∀ j, |z j| ≤ y) (i : m) : |(A *ᵥ z) i| ≤ Fintype.card k * x * y :=
  Bd.mul (l := Unit) (B := Matrix.of fun j _ => z j) hA (fun j _ => hz j) i ()
theorem Bd.submatrix {m' k' : Type} {A : Matrix m k ℝ} {x : ℝ} (h : Bd A x) (r : m' → m)
    (s : k' → k) : Bd (A.submatrix r s) x := fun _ _ => h _ _
theorem posDef_of_minor [Fintype m] [DecidableEq m] [Fintype k] {R : Matrix m k ℝ}
    {B : Matrix k m ℝ} (h : (R * B).det ≠ 0) : (R * Rᵀ).PosDef := by
  refine PosDef.mul_conjTranspose_self R fun x y hxy => ?_
  have h1 : x ᵥ* (R * B) = y ᵥ* (R * B) := by
    rw [← vecMul_vecMul, ← vecMul_vecMul]; exact congrArg (· ᵥ* B) hxy
  exact vecMul_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)) h1
end
end CellEstimates
end
end
section
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem dir_nrm_unit (u : (𝓞 F)ˣ) (x : 𝓞 F) : nrm ((u : 𝓞 F) * x) = nrm x := by
  have h : IsUnit (Algebra.norm ℤ (u : 𝓞 F)) := u.isUnit.map _
  rcases Int.isUnit_iff.1 h with h | h <;> simp [nrm, h]

open Classical in
theorem dir_lattice : ∃ R : ℝ, 0 ≤ R ∧ ∀ x : logSpace F, ∃ u : (𝓞 F)ˣ,
    ‖x + logEmbedding F (Additive.ofMul u)‖ ≤ R := by
  classical
  let b := (basisUnitLattice F).ofZLatticeBasis ℝ (unitLattice F)
  refine ⟨∑ i, ‖b i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun x => ?_⟩
  have hm : (-(ZSpan.floor b x : logSpace F)) ∈ unitLattice F := by
    rw [← (basisUnitLattice F).ofZLatticeBasis_span ℝ]
    exact neg_mem (ZSpan.floor b x).2
  obtain ⟨u, -, hu⟩ := hm
  refine ⟨u.toMul, ?_⟩
  have : logEmbedding F (Additive.ofMul u.toMul) = -(ZSpan.floor b x : logSpace F) := hu
  rw [this, ← sub_eq_add_neg]
  exact ZSpan.norm_fract_le b x

end CellEstimates
end
end
