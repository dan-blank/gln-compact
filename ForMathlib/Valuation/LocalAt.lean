import ForMathlib.CommutativeAlgebra.Localization.UnitIn
import ForMathlib.Valuation.Place.Chevalley
import ForMathlib.Valuation.ZariskiRiemann.Compact
import ForMathlib.Valuation.Extension.Basic
import ForMathlib.Valuation.IntegralClosure.Normalization

theorem ValuationSubring.ne_zero_of_valuation_eq_one {K : Type*} [Field K] {O : ValuationSubring K}
    {a : K} (ha : O.valuation a = 1) : a ≠ 0 :=
  O.valuation.ne_zero_iff.1 (ne_zero_of_eq_one ha)

namespace FunctionField

open ValuationSubring (ne_zero_of_valuation_eq_one)

section Ring

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]
  {A B R : Subalgebra k K} {O : ValuationSubring K}

theorem mem_localAt {a : K} : a ∈ localAt A O ↔ ∃ s ∈ A, O.valuation s = 1 ∧ s * a ∈ A :=
  Iff.rfl

theorem le_localAt (A : Subalgebra k K) (O : ValuationSubring K) : A ≤ localAt A O :=
  fun a ha => mem_localAt.2 ⟨1, one_mem A, map_one _, by rwa [one_mul]⟩

theorem localAt_subset {S : Type*} [SetLike S K] [MulMemClass S K] {D : S}
    (subset : (A : Set K) ⊆ D)
    (inverses : ∀ s ∈ A, O.valuation s = 1 → s⁻¹ ∈ D) : (localAt A O : Set K) ⊆ D := by
  rintro a ⟨s, hs, unit, cleared⟩
  simpa [ne_zero_of_valuation_eq_one unit] using mul_mem (inverses s hs unit) (subset cleared)

theorem isUnitIn_localAt_of_valuation_eq_one {a : K} (ha : a ∈ localAt A O)
    (unit : O.valuation a = 1) : IsUnitIn (localAt A O) a := by
  have ne := ne_zero_of_valuation_eq_one unit
  have ⟨s, hs, s_unit, cleared⟩ := ha
  exact ⟨ne, ha, s * a, cleared, by simp [s_unit, unit], by simpa [ne]⟩

theorem localAt_le_localAt (h : A ≤ localAt B O) : localAt A O ≤ localAt B O :=
  localAt_subset h fun _ hs unit ↦ (isUnitIn_localAt_of_valuation_eq_one (h hs) unit).inv_mem

theorem localAt_mono (hAB : A ≤ B) (O : ValuationSubring K) : localAt A O ≤ localAt B O :=
  localAt_le_localAt (hAB.trans (le_localAt B O))

theorem dominates_localAt (hA : (A : Set K) ⊆ O) : Dominates O (localAt A O) where
  subset := localAt_subset hA fun s _ unit ↦ O.mem_of_valuation_le_one _ (by simp [unit])
  inv_mem _ ha unit := (isUnitIn_localAt_of_valuation_eq_one ha unit).inv_mem

noncomputable instance : Algebra A (localAt A O) :=
  (Subalgebra.inclusion (le_localAt A O)).toAlgebra

instance : IsScalarTower A (localAt A O) K := .of_algebraMap_eq fun _ => rfl

instance : IsScalarTower k A (localAt A O) := .of_algebraMap_eq fun _ => rfl

instance isLocalization_localAt_valuation_eq_one (A : Subalgebra k K) (O : ValuationSubring K) :
    IsLocalization ((MonoidHom.mker O.valuation).comap A.val) (localAt A O) := by
  refine (isLocalization_iff _ _).mpr ⟨fun s ↦ ?_, fun x ↦ ?_, fun {a b} hab ↦ ?_⟩
  · exact isUnitIn_iff_isUnit.mp (isUnitIn_localAt_of_valuation_eq_one (le_localAt A O s.1.2) s.2)
  · obtain ⟨s, hsA, hs, hsx⟩ := mem_localAt.mp x.2
    exact ⟨(⟨s * x, hsx⟩, ⟨⟨s, hsA⟩, hs⟩), Subtype.ext (mul_comm (x : K) s)⟩
  · exact ⟨1, by rw [Subalgebra.inclusion_injective (le_localAt A O) hab]⟩

instance [Algebra.FormallySmooth k A] : Algebra.FormallySmooth k (localAt A O) :=
  have : Algebra.FormallySmooth A (localAt A O) :=
    .of_isLocalization ((MonoidHom.mker O.valuation).comap A.val)
  .comp k A _

instance [Algebra.EssFiniteType k A] : Algebra.EssFiniteType k (localAt A O) :=
  have : Algebra.EssFiniteType A (localAt A O) :=
    .of_isLocalization _ ((MonoidHom.mker O.valuation).comap A.val)
  .comp k A _

instance [IsFractionRing A K] : IsFractionRing (localAt A O) K :=
  .isFractionRing_of_isDomain_of_isLocalization ((MonoidHom.mker O.valuation).comap A.val) _ _

theorem localAt_top_eq_top_iff : localAt A ⊤ = ⊤ ↔ IsFractionRing A K := by
  simp only [Algebra.eq_top_iff, mem_localAt, ValuationSubring.valuation_top_eq_one_iff]
  refine ⟨fun h ↦ IsFractionRing.of_field A K fun z ↦ ?_, fun _ z ↦ ?_⟩
  · obtain ⟨s, hs, hs₀, hsz⟩ := h z
    exact ⟨⟨s * z, hsz⟩, ⟨s, hs⟩, by simp [hs₀]⟩
  · obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective A z
    have hs₀ : (s : K) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hs
    exact ⟨s, s.2, hs₀, by simp [mul_div_cancel₀ _ hs₀]⟩

def centre (A : Subalgebra k K) (O : ValuationSubring K) (hA : (A : Set K) ⊆ O) : Ideal A :=
  (IsLocalRing.maximalIdeal O).comap (A.val.toRingHom.codRestrict O fun a => hA a.2)

instance (hA : (A : Set K) ⊆ O) : (centre A O hA).IsPrime := Ideal.comap_isPrime _ _

instance [IsIntegrallyClosedIn A K] : IsIntegrallyClosedIn (localAt A O) K := by
  refine Subring.isIntegrallyClosedIn_iff.2 fun a ha ↦ ?_
  obtain ⟨⟨s, unit⟩, integral : IsIntegral A (s * a)⟩ :=
    ha.exists_multiple_integral_of_isLocalization ((MonoidHom.mker O.valuation).comap A.val)
  exact ⟨s, s.2, unit, normalization_le le_rfl integral⟩

end Ring

end FunctionField
