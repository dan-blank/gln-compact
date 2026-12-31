import AnabelianGeometry.Foundations.Curves.Shafarevich.Statement
namespace PadicSections.G.ResidueLiftLayer

theorem nonempty_place_of_isFunField₃ {k F : Type} [Field k] [Field F] [Algebra k F]
    (h : PadicSections.B.IsFunField k F) : Nonempty (PadicSections.B.HPlace k F) := by
  obtain ⟨x, hx, -⟩ := h.2.1
  let R : Subring F := (algebraMap k F).range
  have hxR : x ∉ R := by
    rintro ⟨c, rfl⟩
    exact hx (isAlgebraic_algebraMap c)
  letI : Algebra k R := (algebraMap k F).rangeRestrict.toAlgebra
  have : IsScalarTower k R F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral k R := ⟨fun ⟨_, c, rfl⟩ => by
    have : (⟨algebraMap k F c, c, rfl⟩ : R) = algebraMap k R c := rfl
    rw [this]; exact isIntegral_algebraMap⟩
  have : IsIntegrallyClosedIn R F := by
    rw [isIntegrallyClosedIn_iff]
    refine ⟨Subtype.val_injective, fun {y} hy => ?_⟩
    have hyk : IsIntegral k y := isIntegral_trans (R := k) (A := R) y hy
    obtain ⟨c, hc⟩ := h.2.2 y hyk.isAlgebraic
    exact ⟨⟨algebraMap k F c, c, rfl⟩, hc⟩
  obtain ⟨V, hRV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  refine ⟨⟨V, fun c => hRV ⟨c, rfl⟩, fun hT => hxV ?_⟩⟩
  rw [hT]; trivial

open IsLocalRing

theorem lt_one_iff {F : Type} [Field F] (B : ValuationSubring F) (x : F) :
    B.valuation x < 1 ↔ (x = 0 ∨ x⁻¹ ∉ B) := by
  by_cases h0 : x = 0
  · simp [h0]
  · simp only [h0, false_or]
    rw [← B.valuation_le_one_iff, map_inv₀, inv_le_one₀ (B.valuation.pos_iff.2 h0), not_le]

end PadicSections.G.ResidueLiftLayer
