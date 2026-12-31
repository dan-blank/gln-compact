import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyConditions
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroCalculus

noncomputable section

namespace PadicSections
namespace G

open B FrattiniFrame
open Pointwise

namespace FamCut

open HR

section FamGs

variable (p l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K)))

def IsCurveFamilyWithTransports (C : CurveFamilyAnyGenus p l n K π) : Prop :=
  (∀ s ∈ PL, B.IsFunField (kF (K := K) p) (C.L s) ∧ B.IsGenus (kF (K := K) p) (C.L s) (C.g : ℤ) ∧
    Function.Injective (C.S s) ∧ twHypS (Set.range (C.S s)) ∧ IsAlgClosed (C.A s) ∧
    Algebra.IsAlgebraic (C.L s) (C.A s) ∧
    ∀ i, ∃ W : towerPlace (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s)),
      twOverSet _ (C.L s) {C.S s i} _ W.1 ∧ ∃ f : π.ker, (twStab W).map (C.al s).toMulEquiv.toMonoidHom =
        MulAut.conj f • (Subgroup.zpowers (c i)).topologicalClosure) ∧
  (∀ g s s' (h : HE.act g s = s'), s ∈ PL → ∀ x y : kF (K := K) p, (y : HE.Cl K) = g x →
    C.tr g s s' h (algebraMap _ _ x) = algebraMap _ _ y) ∧
  (∀ g g' s s' s'' (h₁ : HE.act (g * g') s = s'') (h₂ : HE.act g s' = s'') (h₃ : HE.act g' s = s'), s ∈ PL →
    ∀ x, C.tr (g * g') s s'' h₁ x = C.tr g s' s'' h₂ (C.tr g' s s' h₃ x)) ∧
  (∀ g s s' (h : HE.act g s = s'), s ∈ PL → ∀ i, (C.S s' i).1 = (C.S s i).1.comap (C.tr g s s' h).symm.toRingHom) ∧
  (∀ g s (h : HE.act g s = s), s ∈ PL → ∀ x, {y | ∃ m : ℕ, (⇑(C.tr g s s h))^[m] x = y}.Finite) ∧
  (∀ g s (h : HE.act g s = s), s ∈ PL → HE.InertAt g s → ∀ x, C.tr g s s h x = x) ∧
  (∀ g s s' (h : HE.act g s = s'), s ∈ PL →
    ∀ gh : twT (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s)) ≃+*
        twT (kF (K := K) p) (C.L s') (C.A s') l (Set.range (C.S s')),
      (∀ x : C.L s, gh (algebraMap _ _ x) = algebraMap _ _ (C.tr g s s' h x)) →
      ∃ e : E, π e = g ∧ ∀ τ τ', (∀ x, τ' (gh x) = gh (τ x)) →
        ((C.al s' τ' : π.ker) : E) = e * (C.al s τ : E) * e⁻¹)

end FamGs

end FamCut
end G
end PadicSections
