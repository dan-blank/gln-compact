import GaussianModel.RankTwo.Multipliers.Jets.Inclusion
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.FatPointGeneric

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Hulls Jets

namespace MovingFatPoint
variable {K : Ground} {O : Origin₃ K} {B : Ball} {u : ℕ → ℕ} {T : MovingFatPoint O B u} {X Y : ℕ → Sys (Fun K.k)} {ε : ℝ}

theorem Serves.dist_value_sub (x : T.Serves X) (y : T.Serves Y) (e : 0 < ε) (small : ε ≤ 1 / 2) : ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n;
    ∀ (U : Set Site) (N A Q N' A'), Disjoint p.sites U ∧ On U Q ∧ On Uᶜ N ∧ On Uᶜ A → On p.sitesᶜ N ∧ On p.sitesᶜ A ∧ On p.sitesᶜ N' ∧ On p.sitesᶜ A' →
    K.S.V.const Q → sys N A = X n → sys N' A' = Y n → N ⊓ Q ≤ N' → exc (N ⊓ Q ⊓ A) A' ≤ ε * exc N' A' → exc N' (A' ⊔ N ⊓ Q) ≤ ε * exc N' A' →
    exc N A * rk Q ≤ exc (N ⊓ Q) A' + ε * exc N' A' → exc N A * rk Q ≤ 2 * exc N' A' → letI ρ := exc (p.part ⊓ N') (p.value N' A')
      dist (p.part ⊓ N ⊓ Q ⊓ p.value N A) (p.part ⊓ N ⊓ Q ⊓ p.value N' A') ≤ 48 * ε * ρ ∧ ρ - exc (p.part ⊓ N ⊓ Q) (p.value N' A') ≤ 6 * ε * ρ := by
  filter_upwards [x.rational.over, y.rational.over, x.eventually_excess_value₂ e, y.eventually_excess_value₂ e, x.fibreImageRankLeak_value e, y.exc_le_fibreImageRankLeak e] with n x y exX exY leak unique
  have m := T.mass_pos n
  have mass := MovingFatPoint.mass.eq_1 T n
  generalize T.probe n = p at *
  intro U N A Q N' A' ⟨dis, q, n₁, a₁⟩ ⟨n₀, a₀, n', a'⟩ kq eX eY l d gen ρ two
  have κ := T.frame.isPad.unit_pos n; have := p.pos; have := T.small.weight_pos; have := rk_nonneg Q
  obtain ⟨kn, fa, pX⟩ : K.S.V.const N ∧ K.S.V.field A ∧ _ := Sys.over_sys.1 (eX ▸ x)
  obtain ⟨kn', fa', pY⟩ : K.S.V.const N' ∧ K.S.V.field A' ∧ _ := Sys.over_sys.1 (eY ▸ y)
  have k {Z} (z : K.S.V.const Z) := K.S.V.const.inf p.part_mem z
  have q₀ := Class.inf _ n₀ (On.compl q dis)
  have n₂ := Class.inf _ (On.compl p.on_part dis.symm) n₁
  have o : On Uᶜ (p.value N A) := On.mono (p.on_value n₁ a₁) (Set.union_subset dis.subset_compl_right subset_rfl)
  rw [← compl_compl U] at q
  have x : K.Moving _ _ _ := ⟨p.value_mem kn A, k kn, Class.sup _ p.kernel_mem fa, p.value_le kn A⟩
  have x' : K.Moving _ _ _ := ⟨K.S.V.field.inf x.part (K.S.V.le kq), K.S.V.const.inf (k kn) kq, Class.sup _ p.kernel_mem fa', inf_le_inf_right Q x.le⟩
  have le : p.part ⊓ N ⊓ Q ≤ p.part ⊓ N' := inf_assoc _ N Q ▸ inf_le_inf_left _ l
  have sub := (O.fibreImageRankLeak_le_and_le_add_sub B (u n) x' (k kn') le).1.trans (O.fibreImageRankLeak_le_add_exc_inf B _ x' x.kernel)
  have mul := O.fibreImageRankLeak_mul B (u n) x kq (Class.bot _) o n₂ (Class.sup _ (On.compl p.on_kernel dis.symm) a₁) q (Class.bot _)
  have move := excess_kernel_left p.on_part p.on_kernel q₀ a₀ a'
  have e₁ := (abs_le.1 (exY N' A' _ eY n' a' q₀ (K.S.V.const.inf kn kq) l)).1
  have e₂ := abs_le.1 (exY N' A' _ eY n' a' n' kn' le_rfl)
  rw [← inf_assoc] at e₁ move
  rw [sup_bot_eq, excess_bot₂] at mul
  rw [move, mul] at sub
  have out : exc (p.value N A ⊓ Q) (p.value N' A') ≤ 10 * ε * T.mass n * exc N' A' := by
    have h := unique N' A' _ eY n' a' x'.part (x'.le.trans le)
    rw [mass] at h ⊢
    linear_combination h + 3 * O.weight B * T.frame.κ n * (sub + rk Q * leak N A eX n₀ a₀ + exc p.part p.kernel * (d + ε * two))
  have half : ε * T.mass n * exc N' A' ≤ 2 * ε * exc (p.part ⊓ N') (p.value N' A') := by linear_combination 2 * ε * (e₂.1 + T.mass n * exc N' A' * small)
  rw [exc_sup_eq_sub_of_le l] at gen
  refine ⟨?_, by linear_combination e₁ + e₂.2 + T.mass n * gen + 3 * half⟩
  have a := excess_inf_eq_mul_rk₂ n₂ o q
  rw [excess_eq_rank_sub_rank_inf₂ (p.part ⊓ N ⊓ Q)] at a e₁
  rw [dist_eq_two_mul_excess, excess_inf_right_of_le₂ inf_le_left]
  rw [inf_right_comm _ Q, inf_eq_right.2 x.le] at a ⊢
  linear_combination 2 * out + a + e₁ + rk Q * (abs_le.1 (exX N A N eX n₀ a₀ n₀ kn le_rfl)).2 + T.mass n * (ρ + ε * two) + 24 * half

end MovingFatPoint
end RankTwoForms
