import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.TorsionMarkings

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusOneLevelSubgroup

open HR B

def GenusOneDatumAtPlace {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (p l : ℕ) (π : E →* HE.GK K) (c : Fin n → π.ker) (u : ValuationSubring (HE.Cl K)) (d : ℕ)
    {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (S : Fin n → HPlace (kF (K := K) p) L)
    (al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker)
    (ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S)) (e : E) :
    Prop :=
  HE.DegIs p u d ∧ IsHyperbolicCurveData (kF (K := K) p) L A 1 S ∧ IsInertiaMarking π.ker c l S al ∧ twFrob (p ^ d) ph ∧
    KeepsS l S ph ∧ HE.Fr p (π e) u d ∧ MarkingIntertwinesConj π.ker l S ph al e

end GenusOneLevelSubgroup
end G
end PadicSections
