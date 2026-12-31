import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative
theorem exists_ne_one_hom_zmod_trivial_on (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] (d : IsPGroup p G) (H : Subgroup G) (h : H ≠ ⊤) :
    ∃ φ : G →* Multiplicative (ZMod p), φ ≠ 1 ∧ ∀ g ∈ H, φ g = 1 := by
  obtain ⟨M, m, l⟩ := (eq_top_or_exists_le_coatom H).resolve_left h
  have := d.isNilpotent
  have n : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent m
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.2 m.1
  obtain ⟨k, k0, e⟩ := (d.to_quotient M).nontrivial_iff_card.1 this
  obtain ⟨g, o⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ M) p (e ▸ dvd_pow_self p k0.ne')
  have z : Subgroup.zpowers g = ⊤ := by
    refine Subgroup.comap_injective (QuotientGroup.mk'_surjective M) (m.2 _ (lt_of_le_of_ne (fun a b => ?_) fun q => ?_))
    · rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff a).2 b]; exact one_mem _
    · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
      have : a ∈ M := q ▸ Subgroup.mem_zpowers _
      rw [(QuotientGroup.eq_one_iff a).2 this, orderOf_one] at o
      exact (Fact.out : p.Prime).ne_one o.symm
  have c : Nat.card (G ⧸ M) = p := by rw [← o, ← Nat.card_zpowers, z, Subgroup.card_top]
  let i := mulEquivOfPrimeCardEq (G' := Multiplicative (ZMod p)) c (by simp)
  refine ⟨i.toMonoidHom.comp (QuotientGroup.mk' M), fun q => m.1 (eq_top_iff.2 fun a _ => ?_), fun a b => by simp [(QuotientGroup.eq_one_iff a).2 (l b)]⟩
  simpa using DFunLike.congr_fun q a
end ProPGrothendieck.AbsoluteGenusZero
