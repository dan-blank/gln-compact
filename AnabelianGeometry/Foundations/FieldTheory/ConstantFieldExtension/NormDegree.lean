import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.CompositumStatements
import AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G

open HE

section

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (Cl K) p]

omit [CharP (Cl K) p] in
theorem zero_mem_kSet₂ : (0 : Cl K) ∈ kSet (K := K) p :=
  ⟨1, le_rfl, by rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]⟩

def ClosureConstantsSubfield : Subfield (Cl K) where
  carrier := kSet (K := K) p
  mul_mem' ha hb := (constants_closed_add_mul p ha hb).2.1
  one_mem' := ⟨1, le_rfl, one_pow _⟩
  add_mem' ha hb := (constants_closed_add_mul p ha hb).1
  zero_mem' := zero_mem_kSet₂ p
  neg_mem' {x} hx := by
    have := (constants_closed_add_mul p (zero_mem_kSet₂ p) hx).2.2
    rwa [zero_sub] at this
  inv_mem' x hx := by
    obtain ⟨n, hn, h⟩ := hx
    exact ⟨n, hn, by rw [inv_pow, h]⟩

end

def FiniteOverTranscendental : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K] [CharP (Cl K) p],
    B.IsFunField ka K → ∀ (E : IntermediateField K (Cl K)), FiniteDimensional K E →
    ∀ s0 ∈ CompositumWithConstants p E, s0 ∉ kSet (K := K) p →
    Transcendental (ClosureConstantsSubfield (K := K) p) s0 ∧
    FiniteDimensional (IntermediateField.adjoin (ClosureConstantsSubfield (K := K) p) {s0})
      (IntermediateField.adjoin (IntermediateField.adjoin (ClosureConstantsSubfield (K := K) p) {s0})
        (CompositumWithConstants p E : Set (Cl K)))

end G
end PadicSections

end
