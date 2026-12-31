import Mathlib
import AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.FrobeniusLiftPower

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfAxRedB

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel Classical

section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q : ℕ) (Fs : Finset k)
  (Fb : Polynomial (Polynomial k)) (κ : ℕ) (r : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb)

theorem inj [CharP k p] (π : ConstructionWittRing om q →+* k) (hπ : ∀ a, π (tk om q a) = a) (hκ : 1 ≤ κ) :
    Set.InjOn (TruncatedWittModel.red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ) (TeichmullerLiftedPoints om q (κ + 1) Fs : Set _) := by
  intro x hx y hy hxy
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
  unfold TruncatedWittModel.red at hxy
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at hxy
  obtain ⟨w, hw⟩ := hxy
  have h := congrArg π hw
  rw [map_sub, map_mul, map_pow, map_natCast, hπ, hπ, CharP.cast_eq_zero, zero_pow (by omega),
    zero_mul, sub_eq_zero] at h
  rw [h]

end

end GeoOfAxRedB
end G
end PadicSections
