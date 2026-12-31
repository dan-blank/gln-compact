import AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.GhostComponents
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.GridSurjective
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.SimplexZeros

open MvPolynomial Matrix WittVector Fintype
noncomputable section
namespace MumfordTateTateForms.AW
open MumfordTateTateForms.AS (hd)
variable {q : ℕ} [hq : Fact q.Prime] {w : ℕ} {σ : Type} [Fintype σ]

theorem cnt_le (k : ℕ) : Nat.card {m : σ × Fin w →₀ ℕ // Finsupp.weight (wt q w) m ≤ q ^ (w - 1) * k} ≤
    lv (card σ * w + 1) k * ∏ x : σ × Fin w, q ^ (w - 1 - x.2) := by
  have h0 := card_simplex (σ × Fin w) k
  rw [Fintype.card_prod, Fintype.card_fin] at h0
  haveI : Finite {d : σ × Fin w → ℕ // ∑ x, d x ≤ k} :=
    Nat.finite_of_card_ne_zero (by rw [h0]; exact (Nat.choose_pos (by omega)).ne')
  have hp : ∀ n, 0 < q ^ n := fun n => pow_pos hq.out.pos n
  refine (Nat.card_le_card_of_injective (β := {d : σ × Fin w → ℕ // ∑ x, d x ≤ k} × ∀ x : σ × Fin w, Fin (q ^ (w - 1 - x.2)))
    (fun m => (⟨fun x => m.1 x / q ^ (w - 1 - x.2), ?_⟩, fun x => ⟨m.1 x % q ^ (w - 1 - x.2), Nat.mod_lt _ (hp _)⟩)) fun m m' e => ?_).trans ?_
  · refine Nat.le_of_mul_le_mul_left (le_trans ?_ m.2) (hp (w - 1))
    rw [weight_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    generalize m.1 x = a
    rw [← wt_mul x, mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
  · refine Subtype.ext (Finsupp.ext fun x => ?_)
    have a : m.1 x / q ^ (w - 1 - x.2) = m'.1 x / q ^ (w - 1 - x.2) := congrFun (congrArg Subtype.val (congrArg Prod.fst e)) x
    have b : m.1 x % q ^ (w - 1 - x.2) = m'.1 x % q ^ (w - 1 - x.2) := congrArg Fin.val (congrFun (congrArg Prod.snd e) x)
    rw [← Nat.div_add_mod (m.1 x) (q ^ (w - 1 - x.2)), a, b, Nat.div_add_mod]
  · rw [Nat.card_prod, h0, Nat.card_pi]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, le_refl]
end MumfordTateTateForms.AW
