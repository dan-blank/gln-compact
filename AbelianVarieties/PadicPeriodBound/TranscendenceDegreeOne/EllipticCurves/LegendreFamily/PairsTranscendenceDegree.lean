import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.TensorTransport
import AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.ValueHomomorphism
import AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.DifferentialClosure
import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Shears
import AbelianVarieties.MumfordTate.TateForms.FieldTheory.TranscendenceDegree.Tower

open Complex Matrix IntermediateField
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw

theorem isAlgebraic_map_of_isIntegral_closure {A L E : Type} [CommRing A] [Field L] [Field E] [Algebra L E] {G : Set A} {R : Subring A} (le : Subring.closure G ≤ R)
    (ψ : R →+* E) (h : ∀ v : R, v.1 ∈ G → IsAlgebraic L (ψ v)) (f : R) (hf : IsIntegral (Subring.closure G) f.1) : IsAlgebraic L (ψ f) := by
  obtain ⟨P, m, e⟩ := hf
  let M := algebraicClosure L E
  have q : Subring.closure G ≤ (M.toSubring.comap ψ).map R.subtype := Subring.closure_le.2 fun v hv =>
    ⟨⟨v, le (Subring.subset_closure hv)⟩, mem_algebraicClosure_iff.2 (h _ hv), rfl⟩
  let j : Subring.closure G →+* M := (ψ.comp (Subring.inclusion le)).codRestrict M fun f => by
    obtain ⟨u, hu, e⟩ := q f.2
    obtain rfl : u = Subring.inclusion le f := Subtype.ext e
    exact hu
  have e1 : P.eval₂ (Subring.inclusion le) f = 0 := Subtype.ext ((Polynomial.hom_eval₂ P _ R.subtype _).trans e)
  have e2 : IsIntegral M (ψ f) := ⟨P.map j, m.map j, by
    rw [Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ P _ ψ _).symm.trans (by rw [e1, map_zero])⟩
  exact (isIntegral_trans (R := L) _ e2).isAlgebraic

variable {K₀ : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {io : ℂ →+* ℂ_[p]}

theorem isAlgebraic_values_over_adjoin (h : Std Φ K l) {z x} (hz : z ∈ Φ.T) (hg : Φ.Good io z) (hx : Φ.Near io z x) :
    ∀ w ∈ insert (Φ.val io z x Φ.a) (io '' K ∪ Set.range x), IsAlgebraic (adjoin ℚ (Set.range x)) w := by
  have := h.fin
  have c : ∀ c ∈ K, IsAlgebraic (adjoin ℚ (Set.range x)) (io c) := fun c hc =>
    ((isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨c, hc⟩ : K))).algHom io.toRatAlgHom).tower_top _
  have y : ∀ i, IsAlgebraic (adjoin ℚ (Set.range x)) (x i) := fun i =>
    isAlgebraic_algebraMap (⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x))
  rintro _ (rfl | ⟨w, hw, rfl⟩ | ⟨i, rfl⟩)
  · obtain ⟨ψ, hψ⟩ := val_reg h io hz hg hx
    obtain ⟨k, _, A, _, m, e, -⟩ := a_root h
    let a : RegK Φ K := ⟨fun τ => Φ.a τ, Subring.subset_closure (.inr (.inl rfl))⟩
    have e3 := isAlgebraic_map_of_isIntegral_closure (L := adjoin ℚ (Set.range x)) pol_le ψ (fun v hv => by
      rw [(hψ _).1]
      rcases hv with ⟨w, hw, e⟩ | ⟨i, e⟩
      · rw [show v.1 = cst Φ w from e, val_cst h.fam io hz]; exact c w (mem_localizedIntegers_one_iff.1 hw).1
      · rw [← e, value_extendZero_coordinate h.fam io hz]; exact y i) (Φ.b ^ k * a) (by
        rw [show (Φ.b ^ k * a).1 = fun τ : Φ.T => Φ.b ^ k * Φ.a τ from funext fun τ => by simp [a]]
        exact ⟨A, m, e⟩)
    rw [map_mul, map_pow, map_natCast, (hψ a).1, val_res h.fam io hz] at e3
    exact .of_mul (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 h.fam.toBase.b_dvd.2.1)))
      ((isAlgebraic_nat _).pow _) e3
  · exact c w hw
  · exact y i

theorem trdeg_eq_trdeg_adjoin_range_of_near (h : Std Φ K l) {z x} (hz : z ∈ Φ.T) (hg : Φ.Good io z) (hx : Φ.Near io z x) {K'} (le : K' ≤ K) :
    Algebra.trdeg ℚ (Φ.Kx io K' z x) = Algebra.trdeg ℚ (adjoin ℚ (Set.range x)) :=
  le_antisymm (trdeg_adjoin_le_of_isAlgebraic_image (RingHom.id _) _ _ fun w hw => by
      rw [RingHom.coe_id, Set.image_id]
      exact isAlgebraic_values_over_adjoin h hz hg hx w (Set.insert_subset_insert (Set.union_subset_union_left _ (Set.image_mono le)) hw))
    (trdeg_le_of_injective (inclusion (adjoin.mono _ _ _ fun _ h => .inr (.inr h))) (inclusion_injective _))

end MumfordTateTateForms.LG
