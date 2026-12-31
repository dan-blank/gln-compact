import Mathlib
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.ProPAutomorphisms.FrattiniAutomorphisms

namespace AbsoluteGrothendieck.SenOperatorFreeProP.ProPAutomorphisms
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
open AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms (zmodHom_pow_apply_of_invariant)
variable (Q : Type) [Group Q]

variable {Q}

theorem card_quotient_eq_prime_of_isCoatom [Finite Q] (hQ : IsPGroup p Q) (K : Subgroup Q) [K.Normal]
    (hK : IsCoatom K) : Nat.card (Q ⧸ K) = p := by
  have hQK : IsPGroup p (Q ⧸ K) := hQ.to_quotient K
  have hnt : Nontrivial (Q ⧸ K) := by
    rw [QuotientGroup.nontrivial_iff]; exact hK.1
  obtain ⟨n, hn0, hn⟩ := hQK.nontrivial_iff_card.1 hnt
  have hdvd : p ∣ Nat.card (Q ⧸ K) := by rw [hn]; exact dvd_pow_self p hn0.ne'
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have htop : Subgroup.zpowers g = ⊤ := by
    let H := (Subgroup.zpowers g).comap (QuotientGroup.mk' K)
    have hKH : K ≤ H := fun x hx => by
      show (QuotientGroup.mk' K x) ∈ Subgroup.zpowers g
      rw [show QuotientGroup.mk' K x = 1 from (QuotientGroup.eq_one_iff x).2 hx]
      exact one_mem _
    rcases hK.le_iff.1 hKH with h | h
    · rw [eq_top_iff]
      intro y _
      induction y using QuotientGroup.induction_on with
      | H x =>
        have hx : x ∈ H := h ▸ Subgroup.mem_top x
        exact hx
    · exfalso
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
      have hx : x ∈ H := Subgroup.mem_zpowers _
      rw [h] at hx
      rw [(QuotientGroup.eq_one_iff x).2 hx, orderOf_one] at hg
      exact (Fact.out : p.Prime).ne_one hg.symm
  rw [← Subgroup.card_top (G := Q ⧸ K), ← htop, Nat.card_zpowers, hg]

theorem burnside_exists_pow_prime_pow_eq_one [Finite Q] (hQ : IsPGroup p Q) (α : MulAut Q)
    (hα : ∀ (χ : Q →* Multiplicative (ZMod (p ^ 1))) x, χ (α x) = χ x) :
    ∃ e : ℕ, α ^ p ^ e = 1 := by
  have : Finite (MulAut Q) :=
    Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have h0 : orderOf α ≠ 0 := (orderOf_pos α).ne'
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ orderOf α → d = p := by
    intro q hq hqd
    have := Fact.mk hq
    by_contra hne
    exact AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms.no_prime_ne_p_order_aut_fixing_characters p hQ q hne (α ^ (orderOf α / q)) (zmodHom_pow_apply_of_invariant p α hα _)
      (orderOf_pow_orderOf_div h0 hqd)
  have he := Nat.eq_prime_pow_of_unique_prime_dvd h0 huniq
  exact ⟨_, by rw [← he, pow_orderOf_eq_one]⟩

end
end
end AbsoluteGrothendieck.SenOperatorFreeProP.ProPAutomorphisms
