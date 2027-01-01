import AbelianVarieties.MumfordTate.ThetaModels.ThetaQuasiPeriodicity
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.AlgebraicHomomorphisms
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.ConjugateTheta

open Abc.ThetaFunction Abc.ComplexTorus Abc.Galois Abc.AbelianVariety Abc.AbelianVariety.Torus
open Matrix CategoryTheory

namespace MumfordTateTateForms.Bridge

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : AlgNumberField} {e : AlgNumbers →+* ℂ}
  {A : Variety K}

theorem four_char (β : ThetaIndexType g) : 4 • realCharacteristic β =
    latticeVector (fun i => ((β.1 i : ℕ) : ℤ), fun i => ((β.2 i : ℕ) : ℤ)) := by
  ext <;> simp [realCharacteristic, latticeVector] <;> ring

theorem symp_char (β : ThetaIndexType g) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ z : ℤ, 4 * realSymplectic (realCharacteristic β) (latticeVector l) = z := by
  refine ⟨_, Eq.trans ?_ (realSymplectic_latticeVector
    (fun i => ((β.1 i : ℕ) : ℤ), fun i => ((β.2 i : ℕ) : ℤ)) l)⟩
  rw [← four_char, ← Nat.cast_smul_eq_nsmul ℝ, realSymplectic_smul_left]
  norm_num

theorem lattice_smul (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    latticeVector (8 • l) = (8 : ℝ) • latticeVector l := by
  ext <;> simp [latticeVector]

theorem T_shift (h : IsPeriodMatrix Ω) (β : ThetaIndexType g) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    levelTranslate 1 (realCharacteristic β + (8 : ℝ) • latticeVector l) (realTheta Ω) = T Ω β := by
  have a := levelTranslate_levelTranslate 1 (realCharacteristic β) (latticeVector (8 • l))
    (realTheta Ω)
  obtain ⟨z, hz⟩ := symp_char β l
  rw [h.levelTranslate_latticeVector_realTheta, Even.neg_one_zpow
    ⟨32 * (l.1 ⬝ᵥ l.2), by
      rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul,
        nsmul_eq_mul]
      push_cast; ring⟩, one_smul, lattice_smul, realSymplectic_smul_left,
    realSymplectic_swap, show 8 * -realSymplectic (realCharacteristic β) (latticeVector l) =
      2 * ((-z : ℤ) : ℝ) by push_cast; linarith] at a
  have b := expPiI_two_mul_intCast (-z)
  push_cast at a b
  rw [one_mul, b, one_smul] at a
  exact a.symm

end MumfordTateTateForms.Bridge
