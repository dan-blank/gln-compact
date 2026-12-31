import AnabelianGeometry.Foundations.Curves.ConstantExtension.LocalData
import AnabelianGeometry.Foundations.Curves.ConstantExtension.FiniteFrobeniusOrbits
import AnabelianGeometry.Foundations.Curves.ConstantExtension.TensorMapGaloisAction
import AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.FrobeniusCongruence
import AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces
import AnabelianGeometry.Foundations.Curves.ChebotarevDegree.SmallDegreePoints

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open Polynomial KummerReductionSourceData

theorem hplace_valuation_eq_one_of_mem_of_inv_mem {kb F : Type} [Field kb] [Field F] [Algebra kb F] (V : B.HPlace kb F)
    (u : F) (hu0 : u ≠ 0) (hu : u ∈ V.1) (hu' : u⁻¹ ∈ V.1) : V.1.valuation u = 1 := by
  have h := (V.1.valuation_le_one_iff u).2 hu
  have h' := (V.1.valuation_le_one_iff u⁻¹).2 hu'
  have hm : V.1.valuation u * V.1.valuation u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
  refine le_antisymm h ?_
  by_contra hlt
  rw [not_le] at hlt
  have := mul_lt_one_of_lt_of_le hlt h'
  rw [hm] at this
  exact lt_irrefl _ this

theorem archimedean_exists_not_valuation_le_valuation_pow {kb F : Type} [Field kb] [Field F] [Algebra kb F] (hF : B.IsFunField kb F)
    (V : B.HPlace kb F) (y : F) (hy : V.1.valuation y < 1) (x : F) (hx : x ≠ 0) :
    ∃ N : ℕ, ¬ V.1.valuation x ≤ V.1.valuation y ^ N := by
  by_cases hxV : x ∈ V.1
  · obtain ⟨T, hT⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
    obtain ⟨m, u, hu, hu', rfl⟩ := exists_unit_mul_unif_pow hF V hT x hxV hx
    have hu0 : u ≠ 0 := left_ne_zero_of_mul hx
    refine ⟨m + 1, fun hle => ?_⟩
    have hyT : V.1.valuation y ≤ V.1.valuation T := hT.2 y hy
    have hT0 : V.1.valuation T ≠ 0 := B.Voc_unif_ne_zero V hT
    rw [map_mul, hplace_valuation_eq_one_of_mem_of_inv_mem V u hu0 hu hu', one_mul, map_pow] at hle
    have h2 : V.1.valuation y ^ (m + 1) ≤ V.1.valuation T ^ (m + 1) := pow_le_pow_left₀ zero_le hyT _
    have h3 : V.1.valuation T ^ (m + 1) < V.1.valuation T ^ m :=
      pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 hT0) hT.1 (Nat.lt_succ_self m)
    exact lt_irrefl _ (lt_of_le_of_lt (hle.trans h2) h3)
  · refine ⟨0, fun hle => hxV ?_⟩
    rw [pow_zero] at hle
    exact (V.1.valuation_le_one_iff x).1 hle


theorem place_eq_of_comap_eq_of_valuation_sub_lt_one (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] (Q : ℕ) (F : Type)
    [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (hK : B.IsFunField k K) (h : IsConstantBaseChange k K Q F ι s) (v : ValuationSubring K) (t θ : K)
    (P : Polynomial k) (hL : PlaceResidueGeneratorData k v t θ P) (V W : B.HPlace (AlgebraicClosure k) F)
    (hV : V.1.comap ι = v) (hW : W.1.comap ι = v) (r : AlgebraicClosure k)
    (hrV : V.1.valuation (ι θ - algebraMap (AlgebraicClosure k) F r) < 1)
    (hrW : W.1.valuation (ι θ - algebraMap (AlgebraicClosure k) F r) < 1) : V = W := by
  have hF := isFunField_of_isConstantBaseChange k K Q F ι s hK h
  have aV := fun x hx => archimedean_exists_not_valuation_le_valuation_pow hF V (ι t) ((valuation_map_lt_one_iff_of_comap_eq₄ k ι v V hV t).2 hL.ht) x hx
  have aW := fun x hx => archimedean_exists_not_valuation_le_valuation_pow hF W (ι t) ((valuation_map_lt_one_iff_of_comap_eq₄ k ι v W hW t).2 hL.ht) x hx
  exact Subtype.ext (le_antisymm
    (place_le_of_valuation_sub_lt_one k ι h.1 v t θ P V hL W hV hW h.2.1 aV r hrV hrW)
    (place_le_of_valuation_sub_lt_one k ι h.1 v t θ P W hL V hW hV h.2.1 aW r hrW hrV))

end ConstantBaseChange
end G
end PadicSections
