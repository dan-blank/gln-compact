import AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.Defs
import AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.ThetaJetDifferentiable
import AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.Jets
import AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.DerivationBaseChange

open Complex Matrix

namespace MumfordTateTateForms.AH

variable {g d e : ℕ} {J : Type} [Fintype J] [DecidableEq J] {w : Ten ℤ J (g + g)}
  {k : Mat ℝ (g + g)} {Ω u A : Mat ℂ g} {β : Mat ℤ (g + g)}

namespace Je

theorem periodMatrix_mulVec (Ω : Mat ℂ g) (x : Fin (g + g) → ℂ) : NormalizedPeriodMatrix Ω *ᵥ x = Ω *ᵥ fs x + sn x := by
  ext i
  simp [-Fin.natAdd_eq_addNat, NormalizedPeriodMatrix, mulVec, dotProduct, Fin.sum_univ_add, Pi.single_apply, fs, sn]
theorem blk_vec (a b c d : Mat ℂ g) (x : Fin (g + g) → ℂ) :
    fs (blk a b c d *ᵥ x) = a *ᵥ fs x + b *ᵥ sn x ∧ sn (blk a b c d *ᵥ x) = c *ᵥ fs x + d *ᵥ sn x := by
  constructor <;> ext i <;> simp [-Fin.natAdd_eq_addNat, blk, mulVec, dotProduct, Fin.sum_univ_add, fs, sn]

end Je
end MumfordTateTateForms.AH
