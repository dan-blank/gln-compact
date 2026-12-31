import AnabelianGeometry.Foundations.MagnusExpansion.FreeGroupSymbols

namespace PadicSections
namespace MagnusFiltration

noncomputable def StepIff.proj (p : ℕ) {X : Type} (wt : X → ℕ) {n k : ℕ} (hk : k ≤ n) :
    Trunc p wt n →+* Trunc p wt k :=
  RingQuot.lift ⟨RingQuot.mkRingHom (TruncRel p wt k), fun a b h => by
    obtain ⟨hb, j, l, hl, ha⟩ := h
    exact RingQuot.mkRingHom_rel ⟨hb, j, l, le_trans hk hl, ha⟩⟩

theorem StepIff.proj_mk (p : ℕ) {X : Type} (wt : X → ℕ) {n k : ℕ} (hk : k ≤ n)
    (P : FreeAlgebra ℤ X) :
    StepIff.proj p wt hk (RingQuot.mkRingHom (TruncRel p wt n) P) =
      RingQuot.mkRingHom (TruncRel p wt k) P := by
  unfold StepIff.proj
  exact RingQuot.lift_mkRingHom_apply _ _ _

end MagnusFiltration
end PadicSections
