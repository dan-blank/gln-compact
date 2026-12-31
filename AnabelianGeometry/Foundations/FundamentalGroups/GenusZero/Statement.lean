import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusZeroNumberField

open B

variable {G : Type} [Group G]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']

def KernelMarkedClosure {n : ℕ} (F : Subgroup E) (c : Fin n → F) (i : Fin n) : Subgroup F :=
  (Subgroup.zpowers (c i)).topologicalClosure

def Keeps {n : ℕ} (π : E →* G) (c : Fin n → π.ker) : Prop :=
  ∀ (e : E) (i : Fin n), ∃ f : π.ker,
    (fun x : π.ker => e * (x : E) * e⁻¹) '' (KernelMarkedClosure π.ker c i : Set π.ker) =
      (fun x : π.ker => (f : E) * (x : E) * (f : E)⁻¹) '' (KernelMarkedClosure π.ker c i : Set π.ker)

variable {K : Type} [Field K]

def nrm (u : ValuationSubring (HE.Cl K)) : ℕ :=
  Nat.card (IsLocalRing.ResidueField (HE.below u))

end GenusZeroNumberField

end G
end PadicSections
