import GaussianModel.RankTwo.Automorphic.Defs
import GaussianModel.RankTwo.Automorphic.CharacterFamilies.HeckeCharacters
import GaussianModel.RankTwo.Automorphic.Ideals.Counting

noncomputable section
namespace Automorphic.Family
open NumberField NumberField.Units dirichletUnitTheorem Finset Filter ComplexConjugate Classical
open GaussianFoundations.Statement.Hecke (arch arch_apply unitaryComplexCharacter_eq absNorm_span)
open scoped ContDiff FourierTransform SchwartzMap Real
variable {F : Type} [Field F] [NumberField F] {g : 𝓢(ℝ, ℂ)} {μ ν : 𝓞 F}

variable (F) (k : HasCompactSupport g)
include k

omit k in
theorem exists_small_partner : ∃ D : ℕ, ∀ 𝔫 ≠ ⊥, ∃ 𝔞 : Ideal (𝓞 F), 𝔞.absNorm ≤ D ∧ ∃ ν ≠ 0, 𝔞 * 𝔫 = .span {ν} := by
  choose 𝔞 h using ClassGroup.mk0_surjective (R := 𝓞 F)
  obtain ⟨D, d⟩ := Finite.exists_le fun i => (𝔞 i).1.absNorm
  refine ⟨D, fun 𝔫 n => ?_⟩
  have := ClassGroup.mk0_eq_mk0_inv_iff.1 (h (ClassGroup.mk0 ⟨𝔫, mem_nonZeroDivisors_of_ne_zero n⟩)⁻¹)
  exact ⟨𝔞 _, d _, this⟩

omit k

end Automorphic.Family
