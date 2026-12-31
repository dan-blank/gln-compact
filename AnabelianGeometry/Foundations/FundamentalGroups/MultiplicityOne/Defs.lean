import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.IntertwiningSteps

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace MultiplicityOne₂
open B

structure Cv (l : ℕ) where
  k : Type
  L : Type
  A : Type
  [fk : Field k] [fL : Field L] [fA : Field A] [akL : Algebra k L] [aLA : Algebra L A]
  hyp : IsAlgClosed k ∧ (ringChar k).Prime ∧ PadicSections.V.IsAlgebraicOverFiniteField k ∧ (l : k) ≠ 0 ∧ IsFunField k L ∧ IsAlgClosed A ∧
    Algebra.IsAlgebraic L A
attribute [instance] Cv.fk Cv.fL Cv.fA Cv.akL Cv.aLA

variable {l n : ℕ} {G E E' : Type} [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']

def FrobeniusMarkingWitness (π : E →* G) (c : Fin n → π.ker) (C : Cv l) (S : Set (HPlace C.k C.L)) (lab : Fin n → HPlace C.k C.L) (Q : ℕ)
    (al : towerGaloisGroup₂ C.k C.L C.A l S ≃ₜ* π.ker) (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S) (e : E) : Prop :=
  Function.Injective lab ∧ Set.range lab = S ∧ twHypS S ∧ twFrob Q ph ∧ (∀ i, CurveTraceFormula.phFix ph (lab i)) ∧
  (∀ i, ∃ W : towerPlace C.k C.L C.A l S, CurveTraceFormula.lies W (lab i) ∧ ∃ f : π.ker,
    (twStab W).map al.toMulEquiv.toMonoidHom = MulAut.conj f • GenusZeroNumberField.KernelMarkedClosure π.ker c i) ∧
  ∀ σ σ', twIsConj ph σ σ' → ((al σ' : π.ker) : E) = e * (al σ : E) * e⁻¹

def PreservesCuspGroups (π : E →* G) (π' : E' →* G) (c : Fin n → π.ker) (c' : Fin n → π'.ker) (be : π.ker ≃ₜ* π'.ker) : Prop :=
  ∀ i, ∃ f : π'.ker, (GenusZeroNumberField.KernelMarkedClosure π.ker c i).map be.toMulEquiv.toMonoidHom = MulAut.conj f • GenusZeroNumberField.KernelMarkedClosure π'.ker c' i

def ActsInnerModFrattini (l m : ℕ) (π : E →* G) (g : G) : Prop :=
  ∃ e, π e = g ∧ ∀ x : π.ker, x⁻¹ * MulAut.conjNormal e x ∈ FrattiniFrame.frattiniSeries₂ π.ker l m

end MultiplicityOne₂
open MultiplicityOne₂

end G
end PadicSections
