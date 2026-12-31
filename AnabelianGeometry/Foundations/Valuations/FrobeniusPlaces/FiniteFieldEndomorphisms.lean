import AnabelianGeometry.Foundations.FieldTheory.GaloisHomomorphism.Datum

noncomputable section

namespace PadicSections
namespace G
namespace FiniteConstantFieldAction

open HE

theorem finite_subfield_end_eq_pow_card {E : Type} [Field E] (A B : Subfield E) (hAB : A ≤ B) [Finite B] (δ : E →+* E)
    (hδB : ∀ c ∈ B, δ c ∈ B) (hδA : ∀ c ∈ A, δ c = c) :
    ∃ a : ℕ, ∀ c ∈ B, δ c = c ^ (Nat.card A ^ a) := by
  classical
  let _ : Algebra A B := (Subfield.inclusion hAB).toAlgebra
  have : Finite A := Finite.of_injective _ (Subfield.inclusion hAB).injective
  let _ : Fintype A := Fintype.ofFinite A
  let δB : B →ₐ[A] B :=
    { toFun := fun c => ⟨δ c, hδB c c.2⟩
      map_one' := Subtype.ext (map_one δ)
      map_mul' := fun x y => Subtype.ext (map_mul δ _ _)
      map_zero' := Subtype.ext (map_zero δ)
      map_add' := fun x y => Subtype.ext (map_add δ _ _)
      commutes' := fun r => Subtype.ext (hδA r r.2) }
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow A B).2 δB
  refine ⟨n.1, fun c hc => ?_⟩
  have h1 := congrArg (fun f : B →ₐ[A] B => ((f ⟨c, hc⟩ : B) : E)) hn
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] at h1
  rw [Nat.card_eq_fintype_card]
  calc δ c = ((δB ⟨c, hc⟩ : B) : E) := rfl
    _ = _ := h1.symm
    _ = c ^ (Fintype.card A ^ n.1) := by simp

variable {K : Type} [Field K]

theorem mem_act (g : GK K) (u : ValuationSubring (Cl K)) (a : Cl K) : a ∈ act g u ↔ g.symm a ∈ u :=
  Iff.rfl

theorem act_mul (g h : GK K) (u : ValuationSubring (Cl K)) : act (g * h) u = act g (act h u) := by
  ext a
  simp only [mem_act]
  rfl

theorem act_one (u : ValuationSubring (Cl K)) : act (1 : GK K) u = u := by
  ext a; rfl

theorem below_act (g : GK K) (u : ValuationSubring (Cl K)) : below (act g u) = below u := by
  ext a
  show g.symm (algebraMap K (Cl K) a) ∈ u ↔ algebraMap K (Cl K) a ∈ u
  rw [AlgEquiv.commutes]

end FiniteConstantFieldAction
end G
end PadicSections
