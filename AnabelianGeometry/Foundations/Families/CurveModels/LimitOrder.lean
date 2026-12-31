import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField
import AnabelianGeometry.Foundations.Families.CurveModels.ValuationOrder

noncomputable section

namespace PadicSections
namespace G
namespace LimitValuationOrder

open ValuationOrderComparison UltralimitFunctionField

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

theorem mk_eq_iff (w w' : ∀ i, L i) : UltralimitFunctionField.mk U w = UltralimitFunctionField.mk U w' ↔ ∀ᶠ i in (U : Filter ℕ), w i = w' i := by
  rw [Ideal.Quotient.eq]
  change (∀ᶠ i in (U : Filter ℕ), (w - w') i = 0) ↔ _
  simp [sub_eq_zero]

theorem mk_eq_zero_iff (w : ∀ i, L i) : UltralimitFunctionField.mk U w = 0 ↔ ∀ᶠ i in (U : Filter ℕ), w i = 0 := by
  rw [show (0 : UP U L) = UltralimitFunctionField.mk U 0 from rfl, mk_eq_iff]; rfl

theorem mk_mul (w w' : ∀ i, L i) : UltralimitFunctionField.mk U (fun i => w i * w' i) = UltralimitFunctionField.mk U w * UltralimitFunctionField.mk U w' :=
  map_mul (Ideal.Quotient.mk _) w w'

theorem mk_inv (w : ∀ i, L i) : UltralimitFunctionField.mk U (fun i => (w i)⁻¹) = (UltralimitFunctionField.mk U w)⁻¹ := by
  by_cases h : ∀ᶠ i in (U : Filter ℕ), w i = 0
  · rw [(mk_eq_zero_iff w).2 h, inv_zero, mk_eq_zero_iff]
    filter_upwards [h] with i hi
    simp [hi]
  · have h' : ∀ᶠ i in (U : Filter ℕ), w i ≠ 0 := Ultrafilter.eventually_not.2 h
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [← mk_mul, show (1 : UP U L) = UltralimitFunctionField.mk U 1 from rfl, mk_eq_iff]
    filter_upwards [h'] with i hi
    simp [hi]

variable {Sf : Type} [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (P : ∀ i, B.HPlace (k i) (L i)) (V : ValuationSubring Sf)

structure IsLimitPlaceValuation : Prop where
  range : Set.range iota = BoundedDegreeClasses (k := k) U
  mem : ∀ z, z ∈ V ↔ iota z ∈ limitPlaceSet (U := U) P

variable {iota P V}

theorem IsLimitPlaceValuation.memRep (h : IsLimitPlaceValuation iota P V) {z : Sf} {w : ∀ i, L i} (hz : iota z = UltralimitFunctionField.mk U w) :
    z ∈ V ↔ ∀ᶠ i in (U : Filter ℕ), w i ∈ (P i).1 := by
  rw [h.mem]
  constructor
  · rintro ⟨f, hf, -, hP⟩
    rw [hz, mk_eq_iff] at hf
    filter_upwards [hf, hP] with i h1 h2
    rwa [← h1]
  · intro hw
    have : iota z ∈ BoundedDegreeClasses (k := k) U := h.range ▸ ⟨z, rfl⟩
    obtain ⟨f, hf, hb⟩ := this
    refine ⟨f, hf, hb, ?_⟩
    rw [hz, mk_eq_iff] at hf
    filter_upwards [hf, hw] with i h1 h2
    rwa [h1]

theorem zeroRep {z : Sf} {w : ∀ i, L i} (hz : iota z = UltralimitFunctionField.mk U w) :
    z = 0 ↔ ∀ᶠ i in (U : Filter ℕ), w i = 0 := by
  rw [← mk_eq_zero_iff, ← hz]
  exact ⟨fun h => by rw [h, map_zero], fun h => (map_eq_zero_iff iota iota.toRingHom.injective).1 h⟩

theorem IsLimitPlaceValuation.le (h : IsLimitPlaceValuation iota P V) {a b : Sf} {wa wb : ∀ i, L i} (ha : iota a = UltralimitFunctionField.mk U wa)
    (hb : iota b = UltralimitFunctionField.mk U wb) :
    V.valuation a ≤ V.valuation b ↔ ∀ᶠ i in (U : Filter ℕ), (P i).1.valuation (wa i) ≤ (P i).1.valuation (wb i) := by
  have hab : iota (a * b⁻¹) = UltralimitFunctionField.mk U (fun i => wa i * (wb i)⁻¹) := by
    rw [mk_mul, mk_inv, map_mul, map_inv₀, ha, hb]
  simp only [le_iff, ne_eq, zeroRep ha, zeroRep hb, h.memRep hab, Filter.eventually_and,
    Ultrafilter.eventually_or, Ultrafilter.eventually_not]

end LimitValuationOrder
end G
end PadicSections
