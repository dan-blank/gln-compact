import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

variable (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

def IsSigmaNumber (Si : Set ℕ) (m : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ m → q ∈ Si

def sgT (Si : Set ℕ) (S : Set (HPlace k L)) : IntermediateField L A :=
  ⨆ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      IsSigmaNumber Si (Module.finrank L E) ∧ twUnramOff k L A S E}, E.1

abbrev sigmaGaloisGroup (Si : Set ℕ) (S : Set (HPlace k L)) : Type := sgT k L A Si S ≃ₐ[L] sgT k L A Si S

variable {k L A}

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

end ProSigmaTower
end G
end PadicSections
