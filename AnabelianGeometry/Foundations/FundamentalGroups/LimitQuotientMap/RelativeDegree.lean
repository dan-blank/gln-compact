import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.DegreeInvariance

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open IntermediateField

def SubfieldElementDegree (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    (M : IntermediateField F E) (y : E) : ℕ :=
  letI : Algebra K M := ((algebraMap F M).comp (algebraMap K F)).toAlgebra
  open Classical in if h : y ∈ M then functionDegree₂ K M ⟨y, h⟩ else 0

end UltralimitFunctionField
end G
end PadicSections

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open IntermediateField

section
variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  (T : ∀ i, IntermediateField (L i) (A i)) (Hs : ∀ i, Subgroup Gal(T i/L i))
  {Sf As : Type} [Field Sf] [Field As] [Algebra Sf As] (Ts : IntermediateField Sf As)
  (Hst : Subgroup Gal(Ts/Sf)) (J : As →+* UP U A)

def FixedFieldImageEqGerms : Prop :=
  J '' {y : As | ∃ h : y ∈ Ts, (⟨y, h⟩ : Ts) ∈ fixedField Hst} =
    {x | ∃ yi : ∀ i, T i, (∀ᶠ i in (U : Filter ℕ), yi i ∈ fixedField (Hs i)) ∧
      (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), SubfieldElementDegree (k i) (L i) (T i) (fixedField (Hs i)) (yi i) ≤ N) ∧
      x = mk U (fun i => (yi i : A i))}

variable {T Hs Ts Hst J}

end

end UltralimitFunctionField
end G
end PadicSections
