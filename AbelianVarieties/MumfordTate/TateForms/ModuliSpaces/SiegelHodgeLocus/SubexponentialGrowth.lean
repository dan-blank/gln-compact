import AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.SeparatingCharacteristics
import AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.HolomorphicBlocks
import AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.LieAlgebraBasis

open Complex Matrix

namespace MumfordTateTateForms.AH

variable {g d e : ℕ} {J : Type} [Fintype J] [DecidableEq J] {w : Ten ℤ J (g + g)}
  {k : Mat ℝ (g + g)} {Ω u A : Mat ℂ g} {β : Mat ℤ (g + g)}

theorem Red.reg {C : ℝ} (h : Red C u) : Reg (C ^ 2) u := fun v => by
  have p := h.1.2.posSemidef
  have h₁ : v ⬝ᵥ v ≤ C * ∑ i, (u i i).im * v i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [h.2.2.1 i, sq_nonneg (v i)]
  have h₂ : 0 ≤ ∑ i, (u i i).im * v i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (p.diag_nonneg (i := i)) (sq_nonneg _)
  have h₃ := h.2.2.2.2 v
  have h₄ : 0 ≤ v ⬝ᵥ u.map im *ᵥ v := p.dotProduct_mulVec_nonneg v
  rcases le_total 0 C with c | c
  · nlinarith [mul_le_mul_of_nonneg_left h₃ c]
  · nlinarith [mul_nonneg (sq_nonneg C) h₄]

end MumfordTateTateForms.AH
