import Mathlib
import AnabelianGeometry.Foundations.NumberFields.PadicEmbeddings.UnitBall
import AnabelianGeometry.Foundations.NumberFields.PadicEmbeddings.RationalIntegers
import AnabelianGeometry.Foundations.Statements.CanonicalModel.Basic
noncomputable section
open Classical
namespace PadicSections.G.ValuationFromEmbedding
open PadicSections.G PadicSections.G.PadicUnitBallPreimage PadicSections.G.RationalIntegers

theorem ne_top {F : Type} [Field F] [CharZero F] (A : ValuationSubring F) (p : ℕ) (hp : p.Prime)
    (h : A.valuation (p : F) < 1) : A ≠ ⊤ := by
  intro hA
  have hp0 : (p : F) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [lt_one_iff _ _ hp0, hA] at h
  exact h (ValuationSubring.mem_top _)

end PadicSections.G.ValuationFromEmbedding
