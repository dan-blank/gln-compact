import Mathlib
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator

noncomputable section

namespace PadicSections
namespace G
namespace StableImageTrace

open Polynomial

abbrev A0 (R : Type) [CommRing R] (Y : Finset R) : Type :=
  Localization.Away (X * ∏ a ∈ Y, (X - C a) : R[X])

abbrev yA (R : Type) [CommRing R] (Y : Finset R) : A0 R Y := algebraMap R[X] (A0 R Y) X

def PoleOrderFiltrationStep (R : Type) [CommRing R] (Y : Finset R) (N : ℕ) : Submodule R (A0 R Y) :=
  Submodule.span R {z | ∃ j : ℕ, j ≤ N * (Y.card + 2) ∧
    z * (algebraMap R[X] (A0 R Y) (X * ∏ a ∈ Y, (X - C a))) ^ N = yA R Y ^ j}

end StableImageTrace
end G
end PadicSections
