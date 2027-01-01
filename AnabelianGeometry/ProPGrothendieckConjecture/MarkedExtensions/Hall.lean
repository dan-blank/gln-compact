import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.HyperbolicMarkedExtension
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.MovingCuspExistence

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
open Pointwise MulAction
theorem hall_exists_pow_prime_pow_eq_one_of_isPGroup {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q) (α : MulAut Q)
    (h : ∀ (l : Q →* Multiplicative (ZMod p)) x, l (α x) = l x) : ∃ a, α ^ p ^ a = 1 := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos α).ne' (fun {r} hr d => ?_) ▸ pow_orderOf_eq_one α⟩
  by_contra c
  have : Fact r.Prime := ⟨hr⟩
  let γ := α ^ (orderOf α / r)
  have o : orderOf γ = r := orderOf_pow_orderOf_div (orderOf_pos α).ne' d
  have k : ∀ (l : Q →* Multiplicative (ZMod p)) (m : ℕ) x, l ((α ^ m) x) = l x := fun l m => by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun x => by rw [pow_succ, MulAut.mul_apply, ih, h]
  let Φ : Subgroup Q := ⨅ l : Q →* Multiplicative (ZMod p), l.ker
  have := subgroup_eq_top_of_characters_zmod_trivial hQ (γ.toMonoidHom.eqLocus (.id _)) fun l hl => MonoidHom.ext fun x => by
    let Y : SubMulAction (Subgroup.zpowers γ) Q := ⟨{y | ∀ l : Q →* Multiplicative (ZMod p), l y = l x}, fun u y hy l => by
      obtain ⟨m, e⟩ := (mem_powers_iff_mem_zpowers (x := γ)).2 u.2
      rw [← hy l, Subgroup.smul_def, ← e]
      exact (pow_mul α _ m ▸ k l _ y :)⟩
    obtain ⟨b, hb⟩ := (hQ.to_subgroup Φ).exists_card_eq
    have e : Y ≃ Φ := (Equiv.mulLeft x⁻¹).subtypeEquiv fun y => by
      simp only [Φ, Subgroup.mem_iInf, MonoidHom.mem_ker, Equiv.coe_mulLeft, map_mul, map_inv, inv_mul_eq_one]
      exact forall_congr' fun _ => eq_comm
    obtain ⟨y, hy⟩ := (IsPGroup.of_card (p := r) (n := 1) (G := Subgroup.zpowers γ) (by simp [o])).nonempty_fixed_point_of_prime_not_dvd_card Y (by
      rw [Nat.card_congr e, hb]; exact fun d => c ((Nat.prime_dvd_prime_iff_eq hr hp.out).1 (hr.dvd_of_dvd_pow d)))
    exact (y.2 l).symm.trans (hl _ (congrArg Subtype.val (hy ⟨γ, Subgroup.mem_zpowers _⟩)))
  rw [show γ = 1 from MulEquiv.ext fun x => this.ge (Subgroup.mem_top x), orderOf_one] at o
  exact hr.ne_one o.symm
end ProPGrothendieck.MarkedExtensions₂
