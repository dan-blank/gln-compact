import Functoriality.SmallRank.AutomorphicForms.CellEstimates.Statement
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
section
open Matrix
noncomputable section
namespace CellEstimates

section
variable {m k l : Type}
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
