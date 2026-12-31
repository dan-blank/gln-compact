import Mathlib
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.NormalSubgroup

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace S3Base

variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]

variable (p : ℕ)

theorem fixing [IsGalois F E] :
    (S3M Om F E p).fixingSubgroup = S3N Om F E p :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨S3N Om F E p, nClosed Om F E p⟩

theorem galois [IsGalois F E] : IsGalois F (S3M Om F E p) := by
  rw [← InfiniteGalois.normal_iff_isGalois, fixing]
  exact nNormal Om F E p

theorem ker [IsGalois F E] (τ : E ≃ₐ[F] E) :
    (∀ a : S3M Om F E p, τ a = a) ↔ τ ∈ S3N Om F E p := by
  rw [← fixing, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h a => h a.1 a.2⟩

theorem fixed [IsGalois F E] (a : S3M Om F E p) (h : ∀ σ : MaximalProPGaloisGroup Om F E p, σ a = a) :
    ∃ b : F, a = algebraMap F _ b := by
  have := galois (Om := Om) (F := F) (E := E) p
  have ha : a ∈ (⊥ : IntermediateField F (S3M Om F E p)) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField F (S3M Om F E p)),
      IntermediateField.mem_fixedField_iff]
    intro σ _
    exact h σ
  rw [IntermediateField.mem_bot] at ha
  obtain ⟨b, hb⟩ := ha
  exact ⟨b, hb.symm⟩

theorem lift [Normal F E] (σ : MaximalProPGaloisGroup Om F E p) :
    ∃ τ : E ≃ₐ[F] E, ∀ a : S3M Om F E p, (τ a : E) = σ a :=
  ⟨σ.liftNormal E, fun a => σ.liftNormal_commutes E a⟩

end S3Base
end K
end PadicSections

end
