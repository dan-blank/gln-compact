import AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.Defs
import AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Existence
import AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.ThetaJetDifferentiable
import AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.ThetaDifferentiable

open Complex Matrix

namespace MumfordTateTateForms.AH
open Je

variable {g d e : ℕ} {J : Type} [Fintype J] [DecidableEq J] {w : Ten ℤ J (g + g)}
  {k : Mat ℝ (g + g)} {Ω u A : Mat ℂ g} {β : Mat ℤ (g + g)}

theorem Je.top_O₀ (Ω : Mat ℂ g) : top (O₀ Ω) = NormalizedPeriodMatrix Ω := by
  ext i j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp [-Fin.natAdd_eq_addNat, top, O₀, blk, NormalizedPeriodMatrix, one_apply, Pi.single_apply, eq_comm]
theorem Je.bot_O₀ (Ω : Mat ℂ g) (x) : bot (O₀ Ω) *ᵥ rc x = (-(2 * Real.pi * I) : ℂ) • rc (fs x) := by
  ext i
  simp [-Fin.natAdd_eq_addNat, bot, O₀, blk, mulVec, dotProduct, Fin.sum_univ_add, one_apply, rc, fs]
theorem jet_nil (p : FactorCharacteristic g) : jt Ω p [] = p.1 * thetaConstantWithChar Ω p.2 := by simp [jt, hth, thetaConstantWithChar]
theorem sec_eq (h : Sieg Ω) (p : FactorCharacteristic g) : Differentiable ℂ (hth Ω p.2) ∧ ∀ x, sec Ω p x
    = exp (Real.pi * I * (rc (fs x) ⬝ᵥ NormalizedPeriodMatrix Ω *ᵥ rc x)) * (p.1 * hth Ω p.2 (NormalizedPeriodMatrix Ω *ᵥ rc x)) := by
  refine ⟨fold_diff h _ [], fun x => ?_⟩
  rw [sec, Pi.smul_apply, ← frameTranslate_holomorphicTheta_zero h, tx, top_O₀, bot_O₀, add_zero, add_zero, smul_eq_mul,
    mul_left_comm, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  congr 2; ring
theorem holomorphic_thetaJet (p : FactorCharacteristic g) (L : List (Fin g)) (hL : L.length ≤ 2) : HolS fun Ω => jt Ω p L := by
  intro d X Φ _ hs hd
  refine DifferentiableOn.congr (f := fun z => p.1 * ser L p.2 (of.symm (Φ z), 0)) (fun z hz => ?_)
    fun z hz => by simp only [jt, fold_ser (hs z hz)]
  obtain ⟨D, hD, -⟩ := ser_deriv (z := (of.symm (Φ z), 0)) (hs z hz) L p.2
  exact (hD.differentiableAt.comp_differentiableWithinAt z (f := fun z => (of.symm (Φ z), 0))
    ((differentiableWithinAt_pi.2 fun i => differentiableWithinAt_pi.2 fun j => hd i j z hz).prodMk
      (differentiableWithinAt_const _))).const_mul _
end MumfordTateTateForms.AH
