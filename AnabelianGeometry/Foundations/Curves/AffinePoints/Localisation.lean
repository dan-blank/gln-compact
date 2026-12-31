import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace LocalizationPointLift

variable {k K : Type} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) [IsFractionRing A K]

abbrev Loc (m : Ideal A) [m.IsPrime] : Subalgebra A K :=
  Localization.subalgebra.ofField K m.primeCompl m.primeCompl_le_nonZeroDivisors

def vm [IsDedekindDomain A] (m : Ideal A) [m.IsMaximal] (hm : m ≠ ⊥) : ValuationSubring K where
  toSubring := (Loc A m).toSubring
  mem_or_inv_mem' x := by
    have : IsDiscreteValuationRing (Loc A m) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hm _
    rcases ValuationRing.isInteger_or_isInteger (Loc A m) x with ⟨a, ha⟩ | ⟨a, ha⟩
    · left; rw [← ha]; exact a.2
    · right; rw [← ha]; exact a.2

variable [IsDedekindDomain A] (m : Ideal A) [m.IsMaximal] (hm : m ≠ ⊥)

theorem mem_localisation_iff (x : K) : x ∈ vm A m hm ↔ ∃ (a s : A) (_ : s ∉ m), x = (a : K) * (s : K)⁻¹ :=
  Iff.rfl

theorem ne_zero_of_not_mem (s : A) (hs : s ∉ m) : (s : K) ≠ 0 := by
  intro h
  apply hs
  have : s = 0 := Subtype.ext h
  rw [this]; exact m.zero_mem


theorem ne_top : vm A m hm ≠ ⊤ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  have ha0' : (a : K) ≠ 0 := fun h => ha0 (Subtype.ext h)
  intro htop
  have : (a : K)⁻¹ ∈ vm A m hm := htop ▸ ValuationSubring.mem_top _
  obtain ⟨b, s, hs, hb⟩ := (mem_localisation_iff A m hm _).mp this
  have hs0 := ne_zero_of_not_mem A m s hs
  have : (s : K) = (a : K) * b := by
    field_simp at hb
    rw [hb]
  have : s = a * b := Subtype.ext this
  exact hs (this ▸ m.mul_mem_right b ha)

theorem uniq (v : ValuationSubring K) (hA : ∀ a : A, (a : K) ∈ v)
    (hmv : ∀ a : A, a ∈ m ↔ v.valuation (a : K) < 1) : v = vm A m hm := by
  have hs1 : ∀ s : A, s ∉ m → v.valuation (s : K) = 1 := fun s hs =>
    le_antisymm (v.valuation_le_one ⟨s, hA s⟩) (not_lt.mp fun h => hs ((hmv s).mpr h))
  ext x
  constructor
  · intro hx
    by_contra hxm
    have hx0 : x ≠ 0 := fun h => hxm (h ▸ (vm A m hm).zero_mem)
    have hi : x⁻¹ ∈ vm A m hm := ((vm A m hm).mem_or_inv_mem x).resolve_left hxm
    obtain ⟨a, s, hs, hxa⟩ := (mem_localisation_iff A m hm _).mp hi
    have hs0 := ne_zero_of_not_mem A m s hs
    by_cases ham : a ∈ m
    · have h1 : v.valuation x⁻¹ < 1 := by
        rw [hxa, map_mul, map_inv₀, hs1 s hs, inv_one, mul_one]; exact (hmv a).mp ham
      have h2 : v.valuation x ≤ 1 := v.valuation_le_one ⟨x, hx⟩
      have h3 : v.valuation x * v.valuation x⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
      have h4 : v.valuation x * v.valuation x⁻¹ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' h2) h1
      exact absurd h3 (ne_of_lt h4)
    · apply hxm
      have ha0 := ne_zero_of_not_mem A m a ham
      have : x = (s : K) * (a : K)⁻¹ := by
        rw [← inv_inv x, hxa, mul_inv, inv_inv, mul_comm]
      rw [this]
      exact (mem_localisation_iff A m hm _).mpr ⟨s, a, ham, rfl⟩
  · intro hx
    obtain ⟨a, s, hs, rfl⟩ := (mem_localisation_iff A m hm _).mp hx
    refine mul_mem (hA a) (v.mem_of_valuation_le_one _ ?_)
    rw [map_inv₀, hs1 s hs, inv_one]

end LocalizationPointLift
end G
end PadicSections
