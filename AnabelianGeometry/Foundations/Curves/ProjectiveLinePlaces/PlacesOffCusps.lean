import Mathlib
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.FrobeniusOnConstants
import AnabelianGeometry.Foundations.Curves.SmallPoints.Uniqueness

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace GenusZeroFamilyPoints

open B ProjectiveLineFamily

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

variable (F : MarkedFamilyData p l n π)
  (hP : ∀ s c, ∃ V : B.HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)), OverPt (F.aK s c) V)
  (hS : ∀ s, Set.range (fun c => placeOverPoint (F.aK s c) (hP s c)) = ptS (F.aK s))
  (hk : ∀ (g : HE.GK K) (x : HE.Cl K), x ∈ kF (K := K) p → g x ∈ kF (K := K) p)

def hpl {s : ValuationSubring (HE.Cl K)} {V : ValuationSubring (RatFunc (kF (K := K) p))}
    (hV : PtQ (gOf F hP hS hk) s V) : HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)) :=
  ⟨V, hV.2.1, hV.1⟩

variable {PL : Set (ValuationSubring (HE.Cl K))} {Gla : ℕ → ℕ → Subgroup (HE.GK K)} {m b : ℕ}

end GenusZeroFamilyPoints
end HR
end G
end PadicSections
