import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.PrimeLevelPerfectness

namespace PadicSections
namespace V

open B

theorem CPPerf_pow {k F : Type} [Field k] [Field F] [Algebra k F] {d : ℕ}
    {e : PicardZero k F → PicardZero k F → k} (hP : WeilPairingProperties₂ d e) (x w : PicardZero k F) (hx : d • x = 0)
    (hw : d • w = 0) : ∀ m : ℕ, e ((m + 1) • x) w = e x w ^ (m + 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have ha : d • ((m + 1) • x) = 0 := by rw [smul_smul, mul_comm, ← smul_smul, hx, smul_zero]
    rw [succ_nsmul, hP.2.1 _ _ _ ha hx hw, ih, ← pow_succ]

end V
end PadicSections
