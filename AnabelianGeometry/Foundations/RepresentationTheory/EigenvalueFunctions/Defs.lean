import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions
import AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.Statements

noncomputable section

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open HR Polynomial

variable (l : ℕ) [Fact l.Prime]

def PadicCyclotomicIntegers (N : ℕ) : Subring (PadicAlgCl l) :=
  Subring.closure (Set.range ((algebraMap ℚ_[l] (PadicAlgCl l)).comp PadicInt.Coe.ringHom) ∪
    {x | x ^ N = 1})

variable {H : Type} [Group H] [TopologicalSpace H]

def IsRep (Hs : Subgroup H) {n : ℕ} (ρ : Hs →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl l)) :
    Prop :=
  (∀ i j, Continuous fun h => (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j) ∧
  ∃ N : ℕ, 1 ≤ N ∧ ∀ h i j, (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j ∈ PadicCyclotomicIntegers l N

abbrev SubgroupData (Dat : Set H) (Hs : Subgroup H) : Type := {h : Hs // (h : H) ∈ Dat}

def EigAt {n : ℕ} (io : Qb →+* PadicAlgCl l) (M : Matrix (Fin n) (Fin n) (PadicAlgCl l))
    (A : Multiset Qbˣ) : Prop :=
  M.charpoly = (A.map fun a => X - C (io (a : Qb))).prod

def VirtualEigenvalueFunctions (Dat : Set H) (Hs : Subgroup H) (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb) :
    Set (SubgroupData Dat Hs → UnitsGroupRing₂) :=
  {f | (∃ (n m : ℕ) (ρp : Hs →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl l))
      (ρm : Hs →* Matrix.GeneralLinearGroup (Fin m) (PadicAlgCl l)),
      IsRep l Hs ρp ∧ IsRep l Hs ρm ∧ ∀ h : SubgroupData Dat Hs, ∃ Ap Am : Multiset Qbˣ,
        f h = ofUnitsMultiset Ap - ofUnitsMultiset Am ∧ EigAt l io (ρp h.1⁻¹ : Matrix (Fin n) (Fin n) (PadicAlgCl l)) Ap ∧
        EigAt l io (ρm h.1⁻¹ : Matrix (Fin m) (Fin m) (PadicAlgCl l)) Am) ∧
    (∀ h, ∀ y ∈ (f h).coeff.support, (y : Qb) ∈ PP) ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ h, groupRingSumHom (f h) ∈ IntermediateField.adjoin ℚ {z : Qb | z ^ N = 1}}

def R0c : Prop :=
  ∀ (Dat : Set H) (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb) (Hs : Subgroup H),
    ∀ f ∈ VirtualEigenvalueFunctions l Dat Hs io PP,
      (∀ (h h' : SubgroupData Dat Hs) (j : ℕ), 1 ≤ j → h'.1 = h.1 ^ j → f h' = groupRingPowerMap j (f h)) ∧
      ∀ (h h' : SubgroupData Dat Hs) (x : Hs), h'.1 = x * h.1 * x⁻¹ → f h' = f h

end VirtualEigenvalueFunctions₂
end G
end PadicSections

end
