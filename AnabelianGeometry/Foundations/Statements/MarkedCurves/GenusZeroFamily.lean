import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.DefinableFunctions
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus

noncomputable section

namespace PadicSections
namespace G
namespace HR

open ProjectiveLineFamily

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

def kEq (hk : ∀ (g : HE.GK K) (x : HE.Cl K), x ∈ kF (K := K) p → g x ∈ kF (K := K) p) (g : HE.GK K) :
    kF (K := K) p ≃+* kF (K := K) p where
  toFun x := ⟨g x, hk g x x.2⟩
  invFun x := ⟨g.symm x, hk g.symm x x.2⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

def trG (hk : ∀ (g : HE.GK K) (x : HE.Cl K), x ∈ kF (K := K) p → g x ∈ kF (K := K) p) (g : HE.GK K) :
    RatFunc (kF (K := K) p) ≃+* RatFunc (kF (K := K) p) :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv (kEq hk g))

def gOf (F : MarkedFamilyData p l n π)
    (hP : ∀ s c, ∃ V : B.HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)), OverPt (F.aK s c) V)
    (hS : ∀ s, Set.range (fun c => placeOverPoint (F.aK s c) (hP s c)) = ptS (F.aK s))
    (hk : ∀ (g : HE.GK K) (x : HE.Cl K), x ∈ kF (K := K) p → g x ∈ kF (K := K) p) : CurveFamilyAnyGenus p l n K π where
  g := 0
  L _ := RatFunc (kF (K := K) p)
  A _ := AlgebraicClosure (RatFunc (kF (K := K) p))
  S s c := placeOverPoint (F.aK s c) (hP s c)
  al s := by rw [hS s]; exact F.al s
  tr g _ _ _ := trG hk g


end HR
end G
end PadicSections
