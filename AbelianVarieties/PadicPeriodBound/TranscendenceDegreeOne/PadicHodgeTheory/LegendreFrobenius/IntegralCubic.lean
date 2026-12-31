import AbelianVarieties.MumfordTate.TateForms.EllipticCurves.Frobenius.KedlayaMatrix
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.KedlayaFrobenius.BinomialSeries
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius

open Polynomial Filter
noncomputable section
namespace MumfordTateTateForms.LG.Sd.K
variable {p : ℕ} [hp : Fact p.Prime]
def O (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' a b := (norm_mul_le _ _).trans (mul_le_one₀ a (norm_nonneg _) b)
  one_mem' := norm_one.le
  add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  zero_mem' := by simp
  neg_mem' a := by simpa using a
abbrev FunctionalSequence (p : ℕ) [Fact p.Prime] := ℕ → (O p)[X] → ℂ_[p]

structure IsFn (G : (O p)[X]) (ρ : FunctionalSequence p) : Prop where
  add : ∀ n R S, ρ n (R + S) = ρ n R + ρ n S
  smul : ∀ n (c : O p) R, ρ n (C c * R) = c * ρ n R
  up : ∀ n R, ρ (n + 1) (G * R) = ρ n R
  ex : ∀ n S, 2 * ρ n (derivative S) = (2 * n + 1) * ρ (n + 1) (S * derivative G)
variable {G Q E : (O p)[X]} {ρ : FunctionalSequence p}

end MumfordTateTateForms.LG.Sd.K
