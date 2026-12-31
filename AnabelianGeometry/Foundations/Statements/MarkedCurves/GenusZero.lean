import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace HR

open B

def kF {K : Type} [Field K] (p : ℕ) : Subfield (HE.Cl K) := Subfield.closure (HE.kSet (K := K) p)

variable {k' : Type} [Field k']

def OverPt (x : Option k') (V : HPlace k' (RatFunc k')) : Prop :=
  match x with
  | some c => V.1.valuation (RatFunc.X - algebraMap k' (RatFunc k') c) < 1
  | none => 1 < V.1.valuation RatFunc.X

def ptS {n : ℕ} (a : Fin n → Option k') : Set (HPlace k' (RatFunc k')) :=
  {V | ∃ i, OverPt (a i) V}

def PtNorm {n : ℕ} (a : Fin n → Option k') : Prop :=
  Function.Injective a ∧ ∀ i : Fin n,
    (i.1 = 0 → a i = some 0) ∧ (i.1 = 1 → a i = some 1) ∧ (i.1 = 2 → a i = none)

abbrev MarkedLineTower (l : ℕ) {n : ℕ} (a : Fin n → Option k') : IntermediateField (RatFunc k') (AlgebraicClosure (RatFunc k')) :=
  twT k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a)

abbrev MarkedLineGaloisGroup (l : ℕ) {n : ℕ} (a : Fin n → Option k') : Type :=
  towerGaloisGroup₂ k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a)

def tM (l : ℕ) {n : ℕ} (a : Fin n → Option k') : MarkedLineTower l a := algebraMap (RatFunc k') _ RatFunc.X

def cM (l : ℕ) {n : ℕ} (a : Fin n → Option k') (c : k') : MarkedLineTower l a :=
  algebraMap (RatFunc k') _ (algebraMap k' (RatFunc k') c)

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def FixesLineCoordinate (l : ℕ) {n : ℕ} (a : Fin n → Option k') (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) : Prop :=
  ph (tM l a) = tM l a

section Law

variable {K : Type} [Field K]

def InertiaInnerOutside {E : Type} [Group E] (π : E →* HE.GK K) (S : Set (ValuationSubring K)) : Prop :=
  ∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ e : E, HE.InertAt (π e) s →
    ∃ f ∈ π.ker, ∀ x ∈ π.ker, e * x * e⁻¹ = f * x * f⁻¹

end Law

end HR
end G
end PadicSections
