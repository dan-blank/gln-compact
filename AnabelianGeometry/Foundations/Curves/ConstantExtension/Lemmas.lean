import AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExistence

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open Polynomial KummerReductionSourceData

theorem constantBaseChange_places_over_place (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] (Q : ℕ) (F : Type)
    [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (hK : B.IsFunField k K) (h : IsConstantBaseChange k K Q F ι s) (v : ValuationSubring K)
    (hv : v ∈ PlacesOverSubfield (K := K) k) :
    {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι = v}.Finite ∧
      {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι = v}.ncard =
        B.HPlace.deg (⟨v, hv.2, hv.1⟩ : B.HPlace k K) := by
  classical
  obtain ⟨t, θ, P, hL, hPi, hdeg⟩ := exists_local_data_of_isFunField k K hK v hv
  have hF := isFunField_of_isConstantBaseChange k K Q F ι s hK h
  have hθ : ∀ V : B.HPlace (AlgebraicClosure k) F, V.1.comap ι = v → ι θ ∈ V.1 := fun V hV => by
    have : θ ∈ V.1.comap ι := hV ▸ hL.hθv
    exact this
  let T : Set (AlgebraicClosure k) := ↑(P.map (algebraMap k (AlgebraicClosure k))).roots.toFinset
  have h1 : ∀ V ∈ {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι = v}, PlaceValue V (ι θ) ∈ T := by
    intro V hV
    simp only [T, Finset.mem_coe, Multiset.mem_toFinset]
    exact mem_roots_of_valuation_sub_lt_one k ι h.1 v θ V hV hL.hθv P hL.hPm hL.hP _ (fontaineMazurCompatibleSystem₂_value hF (hθ V hV))
  have h2 : Set.InjOn (fun V : B.HPlace (AlgebraicClosure k) F => PlaceValue V (ι θ))
      {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι = v} := by
    intro V hV W hW e
    have hrW := fontaineMazurCompatibleSystem₂_value hF (hθ W hW)
    simp only at e
    rw [← e] at hrW
    exact place_eq_of_comap_eq_of_valuation_sub_lt_one k K Q F ι s hK h v t θ P hL V W hV hW _ (fontaineMazurCompatibleSystem₂_value hF (hθ V hV)) hrW
  have hfin : {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι = v}.Finite := by
    refine Set.Finite.of_finite_image ?_ h2
    exact (Finset.finite_toSet _).subset (by rintro _ ⟨V, hV, rfl⟩; exact h1 V hV)
  refine ⟨hfin, ?_⟩
  have hc : {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι = v}.ncard = T.ncard := by
    refine Set.ncard_congr (fun V _ => PlaceValue V (ι θ)) h1 (fun V W hV hW e => h2 hV hW e) ?_
    intro r hr
    simp only [T, Finset.mem_coe, Multiset.mem_toFinset] at hr
    obtain ⟨V, hV, hrV⟩ := exists_place_over_of_root k K Q F ι s hK h v hv t θ P hL hPi r hr
    exact ⟨V, hV, placeValue_eq hrV⟩
  rw [hc, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup
    (Polynomial.nodup_roots (hL.hPs.map (f := algebraMap k (AlgebraicClosure k)))),
    IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_map, hdeg]


end ConstantBaseChange
end G
end PadicSections
