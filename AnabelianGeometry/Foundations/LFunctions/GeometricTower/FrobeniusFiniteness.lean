import Mathlib
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusStatements

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTowerRestriction

open B GeometricTowerFields

theorem constantsGaloisStable₂_holds : ConstantsGaloisStable₂ := by
  intro p K _ σ x hx
  have hs : ∀ y ∈ HE.kSet (K := K) p, σ y ∈ HE.kSet (K := K) p := by
    rintro y ⟨n, hn, hy⟩
    exact ⟨n, hn, by rw [← map_pow, hy]⟩
  have h : kk p K ≤ (kk p K).comap (σ : HE.Cl K →+* HE.Cl K) :=
    Subfield.closure_le.2 (fun y hy => Subfield.subset_closure (hs y hy))
  exact h hx

theorem constantExtensionGaloisStable_holds : ConstantExtensionGaloisStable := by
  intro p K _ σ x hx
  have h1 : (LL p K).map (σ : HE.Cl K →ₐ[K] HE.Cl K) ≤ LL p K := by
    show (IntermediateField.adjoin K ((kk p K : Subfield (HE.Cl K)) : Set (HE.Cl K))).map
      (σ : HE.Cl K →ₐ[K] HE.Cl K) ≤ _
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    exact IntermediateField.subset_adjoin K _ (constantsGaloisStable₂_holds p K σ y hy)
  exact h1 ⟨x, hx, rfl⟩

end FrobeniusTowerRestriction
end G
end PadicSections
