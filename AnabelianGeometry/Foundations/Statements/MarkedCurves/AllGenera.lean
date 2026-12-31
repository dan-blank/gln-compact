import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroReduction

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace HR

open B

section LawG

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def IsInertiaMarking {n : ℕ} (F : Subgroup E) (c : Fin n → F) (l : ℕ) (S : Fin n → HPlace k L)
    (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F) : Prop :=
  ∀ i, ∃ W : towerPlace k L A l (Set.range S), twOverSet k L {S i} _ W.1 ∧
    ∃ f : F, (twStab W).map al.toMulEquiv.toMonoidHom = MulAut.conj f • (Subgroup.zpowers (c i)).topologicalClosure

def MarkingIntertwinesConj {n : ℕ} (F : Subgroup E) (l : ℕ) (S : Fin n → HPlace k L)
    (ph : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S)) (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F)
    (e : E) : Prop :=
  ∀ σ σ', twIsConj ph σ σ' → ((al σ' : F) : E) = e * (al σ : E) * e⁻¹

def KeepsS {n : ℕ} (l : ℕ) (S : Fin n → HPlace k L)
    (ph : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S)) : Prop :=
  ∀ i (W : ValuationSubring (twT k L A l (Set.range S))),
    twOverSet k L {S i} _ W ↔ twOverSet k L {S i} _ (W.comap ph.toRingHom)

def IsHyperbolicCurveData (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {n : ℕ} (g : ℕ)
    (S : Fin n → HPlace k L) : Prop :=
  IsFunField k L ∧ IsGenus k L (g : ℤ) ∧ Function.Injective S ∧ twHypS (Set.range S) ∧ IsAlgClosed A ∧
    Algebra.IsAlgebraic L A

end LawG

end HR
end G
end PadicSections
