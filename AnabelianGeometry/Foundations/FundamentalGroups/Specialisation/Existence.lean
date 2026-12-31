import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Datum

noncomputable section

namespace PadicSections
namespace G
namespace SpecialisationGaussData

open GenusZeroSpecialisation HR SpecialisationDatum

variable {K : Type} [Field K]

structure Pre (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)) where
  Ot : ValuationSubring (RatFunc (HE.Cl K))
  gauss : Gauss u Ot
  w : ValuationSubring (MarkedLineTower l a)
  wOver : w.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) = Ot
  j : IsLocalRing.ResidueField w →+* AlgebraicClosure (RatFunc (ClosureResidueField u))
  jC : ∀ (c : HE.Cl K) (hc : c ∈ u) (h : cM l a c ∈ w),
    j (IsLocalRing.residue w ⟨_, h⟩) =
      algebraMap (RatFunc (ClosureResidueField u)) _ (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (res u c hc))
  jT : ∀ h : tM l a ∈ w, j (IsLocalRing.residue w ⟨_, h⟩) = algebraMap (RatFunc (ClosureResidueField u)) _ RatFunc.X

def Keep (l : ℕ) {n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}
    (P : Pre l a u) : Prop :=
  ∀ (σ : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a), σ x ∈ P.w ↔ x ∈ P.w

end SpecialisationGaussData

open SpecialisationGaussData SpecialisationDatum GenusZeroSpecialisation HR

end G
end PadicSections
