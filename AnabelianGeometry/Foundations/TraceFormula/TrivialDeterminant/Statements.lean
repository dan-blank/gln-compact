import Mathlib
import AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def FrobeniusOperatorLinear : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (C : Set (HPlace k F)), DualTraceFormulaSetting k F p a s C → ∀ H : F,
      (∀ f g : F, grdFr s (p ^ a) H (f + g) = grdFr s (p ^ a) H f + grdFr s (p ^ a) H g) ∧
      (∀ (c : k) (f : F), grdFr s (p ^ a) H (c • f) = c • grdFr s (p ^ a) H f)

def FrobeniusOperatorPreservesLevel : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (C : Set (HPlace k F)), DualTraceFormulaSetting k F p a s C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H →
      ∀ f ∈ riemannRochAddLocalSubmodule k C (-D), grdFr s (p ^ a) H f ∈ riemannRochAddLocalSubmodule k C (-D)

def InducedDetTrivial : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (C : Set (HPlace k F)), DualTraceFormulaSetting k F p a s C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H → 0 < D.deg → ∀ M : ℕ,
      (∀ P : HPlace k F, S P = 0 → ∀ r, 1 ≤ r → r ≤ M → (HPlace.push s)^[r] P ≠ P) →
      ∀ [FiniteDimensional k (DualCohomologyQuotient k C D)] (A : DualCohomologyQuotient k C D →ₗ[k] DualCohomologyQuotient k C D),
        (∀ f : F, A (Submodule.Quotient.mk f) = Submodule.Quotient.mk (grdFr s (p ^ a) H f)) →
        PowerSeries.trunc (M + 1) ((LinearMap.charpoly A).reverse : PowerSeries k) = 1

end G
end PadicSections
