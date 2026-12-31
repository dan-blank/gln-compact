import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs

noncomputable section

namespace PadicSections
namespace G
namespace SpecialisationDatum

open GenusZeroSpecialisation HR

variable {K : Type} [Field K]

def Gauss (u : ValuationSubring (HE.Cl K)) (Ot : ValuationSubring (RatFunc (HE.Cl K))) : Prop :=
  ∀ f : Polynomial (HE.Cl K),
    algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) f ∈ Ot ↔ ∀ m, f.coeff m ∈ u

structure Dat (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)) where
  Ot : ValuationSubring (RatFunc (HE.Cl K))
  gauss : Gauss u Ot
  w : ValuationSubring (MarkedLineTower l a)
  wOver : w.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) = Ot
  keep : ∀ (σ : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a), σ x ∈ w ↔ x ∈ w
  j : IsLocalRing.ResidueField w →+* AlgebraicClosure (RatFunc (ClosureResidueField u))
  jC : ∀ (c : HE.Cl K) (hc : c ∈ u) (h : cM l a c ∈ w),
    j (IsLocalRing.residue w ⟨_, h⟩) =
      algebraMap (RatFunc (ClosureResidueField u)) _ (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (res u c hc))
  jT : ∀ h : tM l a ∈ w, j (IsLocalRing.residue w ⟨_, h⟩) = algebraMap (RatFunc (ClosureResidueField u)) _ RatFunc.X
  onto : ∀ y : MarkedLineTower l (abar u a), ∃ m, j m = y
  sp : MarkedLineGaloisGroup l a ≃ₜ* MarkedLineGaloisGroup l (abar u a)
  comp : ∀ (σ : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a) (hx : x ∈ w) (y : MarkedLineTower l (abar u a)),
    (y : AlgebraicClosure (RatFunc (ClosureResidueField u))) = j (IsLocalRing.residue w ⟨x, hx⟩) →
      ((sp σ y : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) =
        j (IsLocalRing.residue w ⟨σ x, (keep σ x).2 hx⟩)

end SpecialisationDatum

open SpecialisationDatum GenusZeroSpecialisation HR

end G
end PadicSections
