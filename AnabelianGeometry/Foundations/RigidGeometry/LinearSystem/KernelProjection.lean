import Mathlib
import AnabelianGeometry.Foundations.RigidGeometry.TwoVariableSeries.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
def ProjectedKernel {Rg L : Type} [CommRing Rg] [Field L] (φ : Rg →+* L) {n n₁ : ℕ} (ι : Fin n₁ → Fin n) (E : Set (Fin n → Rg)) : Set (Fin n₁ → L) :=
  {y | ∃ a : Fin n → L, (∀ e ∈ E, ∑ i, φ (e i) * a i = 0) ∧ y = a ∘ ι}
def ProjectedKernelSpannedBySubring : Prop := ∀ (Ph : Type) [Field Ph] (Rg : Subring Ph) (n n₁ : ℕ) (ι : Fin n₁ → Fin n) (E : Set (Fin n → Rg)),
  ∃ (p : ℕ) (c : Fin p → Fin n₁ → Rg), LinearIndependent Ph (fun i q => (c i q : Ph)) ∧
    (Submodule.span Ph (Set.range fun i q => (c i q : Ph)) : Set (Fin n₁ → Ph)) = ProjectedKernel Rg.subtype ι E
end PadicSections.G.LocalCurveModels.Q
