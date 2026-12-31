import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

noncomputable section

namespace PadicSections
namespace G
namespace HR

structure FrobeniusPointData where
  I : Type
  Pt : I → Type
  Dg : I → Set ℕ
  fr : (i : I) → ℕ → Equiv.Perm (Pt i)

abbrev PointTupleWithDegree (A : FrobeniusPointData) (r : ℕ) : Type := (i : A.I) × ℕ × (Fin r → A.Pt i)

def FrobeniusPointData.Hyp (A : FrobeniusPointData) : Prop :=
  (∀ i d, d ∈ A.Dg i → 1 ≤ d) ∧ (∀ i d j, d ∈ A.Dg i → 1 ≤ j → d * j ∈ A.Dg i) ∧
  (∀ i d j, d ∈ A.Dg i → 1 ≤ j → A.fr i (d * j) = A.fr i d ^ j) ∧ ∀ i d, d ∈ A.Dg i → {y | A.fr i d y = y}.Finite

def AXs (A : FrobeniusPointData) (r : ℕ) : Set (PointTupleWithDegree A r) :=
  {x | x.2.1 ∈ A.Dg x.1 ∧ Function.Injective x.2.2 ∧ ∀ j, A.fr x.1 x.2.1 (x.2.2 j) = x.2.2 j}

def NewFrobeniusFixedPoints (A : FrobeniusPointData) {r : ℕ} (x : PointTupleWithDegree A r) (d' : ℕ) : Set (A.Pt x.1) :=
  {y | A.fr x.1 d' y = y ∧ y ∉ Set.range x.2.2}

end HR
end G
end PadicSections
