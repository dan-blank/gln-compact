import AbelianVarieties.MumfordTate.ThetaModels.ThetaAlgebraicDependence
import AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TateForms.Rational

open Abc.ThetaFunction Abc.ComplexTorus Abc.Galois Abc.AbelianVariety Abc.AbelianVariety.Torus
open Matrix Complex

namespace MumfordTateTateForms.Bridge

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : AlgNumberField} {e : AlgNumbers →+* ℂ}
  {A : Variety K}

theorem exists_field (K : AlgNumberField) [NumberField K] (e : AlgNumbers →+* ℂ) {s : Set ℂ}
    (hs : s.Finite) (h : ∀ x ∈ s, x ∈ ComplexAlgebraicNumbers) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), (∀ z ∈ K, e z ∈ F) ∧ ∀ x ∈ s, x ∈ F := by
  have := hs.to_subtype
  have h1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ s) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (mem_complexAlgebraicNumbers_iff.1 (h x hx)).isIntegral
  have h2 : FiniteDimensional ℚ (K.map e.toRatAlgHom) :=
    (K.equivMap e.toRatAlgHom).toLinearEquiv.finiteDimensional
  exact ⟨K.map e.toRatAlgHom ⊔ IntermediateField.adjoin ℚ s, ⟨⟩,
    fun z hz => le_sup_left (a := K.map e.toRatAlgHom) ⟨z, hz, rfl⟩,
    fun x hx => le_sup_right (b := IntermediateField.adjoin ℚ s)
      (IntermediateField.subset_adjoin _ _ hx)⟩

end MumfordTateTateForms.Bridge
