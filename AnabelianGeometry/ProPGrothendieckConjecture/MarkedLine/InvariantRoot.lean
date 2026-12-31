import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TameInertia
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PadicPowers

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField PadicInt FinitelyGeneratedFields
variable {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {F : IntermediateField K Ω} {D : Set (ValuationSubring F)}
  {U : ValuationSubring Ω} {ζ : ℕ → Ω}
omit [CharZero K] [IsAlgClosed Ω] in
theorem eq_zero_of_isAlgebraic_of_place_valuation_lt_one (v : IsPlaceTrivialOnConstants K U) {x : Ω} (a : IsAlgebraic K x) (l : U.valuation x < 1) : x = 0 := ((valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ U x).1 l).resolve_right (· (v.2 _ a.inv))
omit [CharZero K] [IsAlgClosed Ω] in
theorem hasValueAtPlace_pow (v : IsPlaceTrivialOnConstants K U) {w : Ω} {d : K} (a : HasValueAtPlace₄ U w d) (n : ℕ) : HasValueAtPlace₄ U (w ^ n) (d ^ n) := by
  induction n with
  | zero => simpa using hasValueAtPlace_algebraMap_const (V := U) (1 : K)
  | succ n o => simpa only [pow_succ] using o.mul v a
theorem exists_pow_eq_of_hasValueAtPlace_pow_of_fixed (dv : RationalPointDecomposition) (cv : Cv F D) (v : LiesOverRationalPointOutside F D U) {w : Ω} {e : K} {n : ℕ} (n0 : n ≠ 0) (a : HasValueAtPlace₄ U (w ^ n) e)
    (o : ∀ (s : Ω ≃ₐ[F] Ω) σ, StabilizesPlaceInducing U s σ → s w = w) : ∃ d, d ^ n = e := by
  have := cv.2.2.2.1
  obtain ⟨d1, d2, -⟩ := dv K Ω F D U cv
  obtain ⟨c, l⟩ := d1 v.1 w ((U.valuation_le_one_iff w).1 ((pow_le_one_iff n0).1 (map_pow U.valuation w n ▸ a.le v.1)))
  obtain ⟨d, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) c).2 fun σ => by
    obtain ⟨s, b⟩ := d2 v σ
    have := U.valuation.map_sub_lt l (valuation_map_eq_of_stabilizes₂ U s b.1 _ ▸ l)
    rw [map_sub s, o s σ b, sub_sub_sub_cancel_left, ← b.2] at this
    exact sub_eq_zero.1 (Subtype.ext (eq_zero_of_isAlgebraic_of_place_valuation_lt_one v.1 (mem_algebraicClosure_iff.1 (σ c - c).2) this))
  exact ⟨d, (hasValueAtPlace_pow v.1 l n).uniq v.1 a⟩
end ProPGrothendieck.MarkedLine
