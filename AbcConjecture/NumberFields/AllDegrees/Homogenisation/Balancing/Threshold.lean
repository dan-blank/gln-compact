import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.FieldStatement

open NumberField Module
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance

namespace Threshold

theorem log_placeRadius (F : Type) [Field F] [NumberField F] :
    Real.log (placeRadius F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDisc F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold placeRadius
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem placeRadius_pos (F : Type) [Field F] [NumberField F] : 0 < placeRadius F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold placeRadius
  positivity

end Threshold

end AbcNumberFields.DegreeFree.Homog.Balance
