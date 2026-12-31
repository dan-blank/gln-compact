import ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Main
import ArtinConjecture.SolubleLayers.FittingIdeals.Points

namespace ArtinSoluble.G.Can
open R Charts BundledLayer Filter Finset
attribute [local irreducible] Ctx.coef

variable {p : ℕ} [Fact p.Prime] {D : Setting p} (C : Ctx D)

abbrev BundledLayer.cut {C : Ctx D} (g : Pair D.Probe C.Ω) (Q : Finset D.Probe) : Pair Q C.Ω :=
  fun t => (g t).submatrix Subtype.val Subtype.val

theorem BundledLayer.eventually_kernel (T : Finset D.Probe) : ∀ᶠ χ in big C, ∃ g : Pair D.Probe C.Ω,
    ∀ Q ⊆ T, (K D).Splits Q → enough (rk D D.K) ≤ Q.card → BasePair χ (cut g Q) := by
  obtain ⟨r, r1, r2⟩ : ∃ r : D.Probe → D.Probe, (∀ q, (r q).w.prime D.K = q.w.prime D.K) ∧
      ∀ q q', q.w.prime D.K = q'.w.prime D.K → r q = r q' :=
    let s := Setoid.ker fun q : D.Probe => q.w.prime D.K
    ⟨fun q => (Quotient.mk s q).out, Quotient.mk_out (s := s), fun _ _ e => congrArg Quotient.out (Quotient.sound e)⟩
  have inj {Q} (h : (K D).Splits Q) : Set.InjOn r Q := fun a ha b hb e =>
    h.distinct a ha b hb (by rw [← r1, e, r1]; exact Place.mem_prime_self _ _)
  by_cases en : enough (rk D D.K) ≤ (T.image r).card
  swap
  · exact .of_forall fun _ => ⟨0, fun Q hQ h k =>
      (en (k.trans (card_le_card_of_injOn r (fun _ a => mem_image_of_mem r (hQ a)) (inj h)))).elim⟩
  have sp : (K D).Splits (T.image r) := ⟨forall_mem_image.2 fun a _ => forall_mem_image.2 fun b _ k =>
    r2 _ _ (by rw [← r1 a, ← r1 b, Place.prime_eq_of_mem k]), fun _ _ => inf_le_right⟩
  have : Nonempty (T.image r) := (card_pos.1 (by unfold enough at en; omega)).to_subtype
  choose! f hf using fun q (h : q ∈ T) => (⟨⟨_, mem_image_of_mem r h⟩, rfl⟩ : ∃ a : T.image r, a.1 = r q)
  filter_upwards [eventually_base C sp en] with χ ⟨⟨g, hg⟩, _⟩
  refine ⟨fun t => (g t).submatrix f f, fun Q hQ h _ => ⟨⟨fun t a b => hg.skew t _ _,
    (Matrix.rank_submatrix_le (diff g) (fun q : Q => f q) fun q : Q => f q).trans hg.rank⟩, fun t => ?_⟩⟩
  have e (q : Q) := hf q (hQ q.2)
  refine (part_pminor_eq_pminor_submatrix (f := fun q : Q => f q) (fun a b k => Subtype.ext (inj h a.2 b.2 ?_)) (g t)).symm.trans ?_
  · rw [← e, ← e]; exact congrArg _ k
  rw [hg.poly, ← Ctx.P_comp]
  unfold groundTwistPolynomial Ctx.P
  rw [Ctx.A_congr_prime (w := fun q : Q => q.1.w) fun q => ?_]
  rw [← r1, ← e]; exact Place.mem_prime_self _ _

theorem BundledLayer.pushes_apply {Q H H' K : Type} [Field K] [Fintype Q] [DecidableEq Q] [Fintype H'] [DecidableEq H] {φ : H' → H}
    {G' : Matrix (Q × H') (Q × H') K} {G} (h : Pushes (Prod.map id φ) G' G) (q q' x k) :
    G (q, φ x) (q', k) = ∑ y with φ y = k, G' (q, x) (q', y) := by
  simpa [sum_filter, Fintype.sum_prod_type, ite_and] using (h (q, x) (q', k)).symm

end ArtinSoluble.G.Can
