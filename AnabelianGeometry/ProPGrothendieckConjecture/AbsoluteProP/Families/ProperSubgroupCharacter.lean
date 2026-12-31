import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
theorem exists_hom_zmod_le_ker_of_ne_top (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [Finite P] (g : IsPGroup p P) (F : Subgroup P) (n : F ≠ ⊤) : ∃ f : P →* Multiplicative (ZMod p), F ≤ f.ker ∧ f.ker ≠ ⊤ := by
  obtain ⟨M, c, l⟩ := (eq_top_or_exists_le_coatom F).resolve_left n
  have := g.isNilpotent
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M normalizerCondition_of_isNilpotent c
  have : Nontrivial (P ⧸ M) := QuotientGroup.nontrivial_iff.2 c.1
  obtain ⟨k, k0, e⟩ := (g.to_quotient M).nontrivial_iff_card.1 this
  obtain ⟨y, o⟩ := exists_prime_orderOf_dvd_card' (G := P ⧸ M) p (e ▸ dvd_pow_self p k0.ne')
  have t : (Subgroup.zpowers y).comap (QuotientGroup.mk' M) = ⊤ := c.2 _ (lt_of_le_of_ne (fun x m => by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 m]; exact one_mem _) fun z => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      rw [(QuotientGroup.eq_one_iff x).2 (z.ge (Subgroup.mem_zpowers _)), orderOf_one] at o
      exact (Fact.out : p.Prime).ne_one o.symm)
  have q : Nat.card (P ⧸ M) = p := by
    rw [← o]
    refine (orderOf_eq_card_of_forall_mem_zpowers fun x => ?_).symm
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    exact t.ge (Subgroup.mem_top x)
  let i : (P ⧸ M) ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq q (by simp)
  have k : (i.toMonoidHom.comp (QuotientGroup.mk' M)).ker = M := Subgroup.ext fun x => by simp
  exact ⟨_, k.symm ▸ l, k.symm ▸ c.1⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
