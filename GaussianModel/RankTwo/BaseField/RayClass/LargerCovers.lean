import GaussianModel.RankTwo.BaseField.RayClass.DegreeOnePrimes

noncomputable section
namespace RayClassTheory.Part
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MulAction MeasureTheory
open GaussianFoundations.Ideles (Place pnorm DegOne)
open Maass.Legs (Factors Selects Restricts mem_primesAbove_of_eq)
variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {F : Type} [Field F] [NumberField F] {Θ : Integers.Theta L} {Z Z' : Flow}
  {div : Place F → L.Div} {N : Cover Θ Z} {N' : Cover Θ Z'} (P : Part div N) {Fr₀ : ℕ → Z}

omit [HasCopies L] in
theorem pnorm_eq_of_pos {𝔭} {p : Nat.Primes} (h : Z.pos (P.Fr 𝔭) = Real.log p) : pnorm 𝔭.1 = p :=
  Nat.cast_injective (Real.log_injOn_pos (prime_pos ⟨_, 𝔭.2⟩) (prime_pos p) ((P.pos_Fr 𝔭).symm.trans h))

omit [HasCopies L] in
theorem mem_of_conj : ∀ᶠ 𝔭 in cofinite, ∀ (w : P.S) (g : Z), IsConj (P.Fr 𝔭) w → g * P.Fr 𝔭 * g⁻¹ = w → g ∈ P.S :=
  P.mem_of_commute.mono fun 𝔭 h w g c e => by
    obtain ⟨s, rfl⟩ := isConj_iff.1 c
    refine (P.S.mul_mem_cancel_left s⁻¹.2).1 (h _ ?_)
    simp [Commute, SemiconjBy, mul_assoc, mul_inv_eq_iff_eq_mul.1 e]

theorem le_of_most {T : Subgroup Z} (o : IsOpen (T : Set Z)) (h : ∀ᶠ x in most Θ.primes, ∀ 𝔭 : DegOne F, Selects Θ.primes div x.1 x.2 𝔭 →
    ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → u ∈ T) : P.S ≤ T := by
  replace o : IsOpen ((P.S ⊓ T : Subgroup Z) : Set Z) := P.isOpen.inter o
  have := finiteIndex P.isOpen; have := finiteIndex o
  have := fixed_eq_of_most N _ _ (isOpen_ker P.isOpen) (isOpen_ker o) (exists_smul_eq Z) ?_ 1
  · exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun l => (Subgroup.index_strictAnti l).ne (by simpa only [map_one, fixed_one] using! this))
  filter_upwards [most_selects P.factors (h.and (most_le_likely P.period)), most_le_likely P.exists_prime] with x some all u per p
  refine Nat.card_le_card_of_surjective (fun c => ⟨Subgroup.quotientMapOfLE inf_le_left c.1, by
    obtain ⟨⟨g⟩, h⟩ := c; exact smul_coset.2 (smul_coset.1 h).1⟩) fun ⟨c, fix⟩ => ?_
  induction c using QuotientGroup.induction_on with | H g
  obtain ⟨𝔭, c⟩ := all u per p ⟨_, smul_coset.1 fix⟩ (isConj_iff.2 ⟨g⁻¹, by simp⟩)
  have pos : Z.pos (P.Fr 𝔭) = Real.log x.1 := by simpa [p] using pos_of_isConj (P.S.subtype.map_isConj c.symm)
  obtain ⟨v, s, mem, k⟩ := some _ (mem_primesAbove_of_eq (P.pnorm_eq_of_pos pos))
  obtain ⟨w, k, per⟩ := k 𝔭 s
  replace mem := mem 𝔭 s w per ((pos_of_isConj (P.S.subtype.map_isConj k)).trans pos)
  obtain ⟨s, e⟩ := isConj_iff.1 (c.symm.trans k)
  refine ⟨⟨(g * s.1⁻¹ : Z), smul_coset.2 ?_⟩, Subtype.ext (QuotientGroup.mk_mul_of_mem _ s⁻¹.2)⟩
  convert Subgroup.mem_inf.2 ⟨w.2, mem⟩ using 1; simp [← e, mul_assoc]

end RayClassTheory.Part
