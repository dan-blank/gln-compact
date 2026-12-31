import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Sections.Semi

noncomputable section

namespace PadicSections
namespace G
namespace PsiValuesOnPowers

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [NeZero p] [CharP K p] (Dq : PsiSemilinearData.Dat K p)
  (hsi : ∀ x, Dq.si x = x ^ p)
include hsi

theorem exp (x : K) : ∃ b : Fin p → K, x = ∑ i, b i ^ p * Dq.y ^ (i : ℕ) := by
  obtain ⟨b, hb⟩ : ∃ b, (Equiv.ofBijective _ Dq.dec).symm x = b := ⟨_, rfl⟩
  have h := Equiv.ofBijective_apply_symm_apply _ Dq.dec x
  rw [hb] at h
  simp only [hsi] at h
  exact ⟨b, h.symm⟩

omit hsi in
theorem cast_pow (n : ℕ) : ((n : K)) ^ p = n := by
  have h := map_natCast (frobenius K p) n
  rwa [frobenius_def] at h

end PsiValuesOnPowers
end G
end PadicSections
