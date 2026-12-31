import Mathlib
import AnabelianGeometry.Foundations.Curves.DualCohomology.FunctionFieldStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def CartierTraceAdmissible {k F : Type} [Field k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (S D : HDiv k F) (H : F) : Prop :=
  (∀ V, S V = 0 ∨ S V = 1) ∧ S ≠ 0 ∧ (∀ V, S V = 0 → D V = 0) ∧
    (∀ P, S (HPlace.push s P) = S P) ∧ (∀ P, D (HPlace.push s P) = D P) ∧
    H ∈ LSp (((p ^ a - 1 : ℕ) : ℤ) • D - S) ∧ s.σ H = H

def grdOrb {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (P : HPlace k F)
    (n : ℕ) : HDiv k F :=
  ∑ j ∈ Finset.range n, Finsupp.single ((HPlace.push s)^[j] P) 1

def grdOrbC {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (P : HPlace k F)
    (n : ℕ) (H : F) : k :=
  ∏ j ∈ Finset.range n, grdVal ((HPlace.push s)^[j] P) H

def GrdIsOrb {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (S : HDiv k F)
    (P : HPlace k F) (n : ℕ) : Prop :=
  1 ≤ n ∧ (HPlace.push s)^[n] P = P ∧ (∀ j, 0 < j → j < n → (HPlace.push s)^[j] P ≠ P) ∧ S P = 0

end G
end PadicSections
