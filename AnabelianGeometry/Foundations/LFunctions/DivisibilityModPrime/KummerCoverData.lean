import Mathlib
import AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.Defs
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

def OneData (kk K : Type) [Field kk] [Field K] [Algebra kk K] (Q : ℕ) (b : K)
    (L1 : Type) [Field L1] [Algebra (AlgebraicClosure kk) L1] (ι : K →+* L1) (y : L1)
    (s : B.ConstantPreservingAut₃ (AlgebraicClosure kk) L1) : Prop :=
  B.IsFunField (AlgebraicClosure kk) L1 ∧
  (∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a)) ∧
  y ^ (Q - 1) = ι b ∧ Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) = ⊤ ∧
  (∀ x : K, s.σ (ι x) = ι x) ∧
  ∀ a : AlgebraicClosure kk, s.σ (algebraMap _ L1 a) = algebraMap _ L1 a ^ Q

section One

variable {kk K L1 : Type} [Field kk] [Field K] [Field L1] [Algebra (AlgebraicClosure kk) L1]

def IsGeometricAut (ι : K →+* L1) (g : B.ConstantPreservingAut₃ (AlgebraicClosure kk) L1) : Prop :=
  (∀ x : K, g.σ (ι x) = ι x) ∧ ∀ a : AlgebraicClosure kk, g.σ (algebraMap _ L1 a) = algebraMap _ L1 a

open Classical in
def chL (y : L1) (g : B.ConstantPreservingAut₃ (AlgebraicClosure kk) L1) : AlgebraicClosure kk :=
  if h : ∃ a : AlgebraicClosure kk, algebraMap _ L1 a * y = g.σ y then Classical.choose h else 0

variable {p : ℕ} [Fact p.Prime]

def Jch (hd : B.PlaceDegreeAutInvariant.{0}) (om : TeichmullerMapData kk p) {Q l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (ι : K →+* L1) (y : L1) :
    Set (B.Pic0Tors (AlgebraicClosure kk) L1 l) :=
  {x | ∀ g, IsGeometricAut ι g → B.Pic0Tors.push hd g l x = (ioT io (om.om (chL y g))).val • x}

def PhJ (hd : B.PlaceDegreeAutInvariant.{0}) (om : TeichmullerMapData kk p) {Q l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (y : L1) (s : B.ConstantPreservingAut₃ (AlgebraicClosure kk) L1)
    (x : B.Pic0Tors (AlgebraicClosure kk) L1 l) : B.Pic0Tors (AlgebraicClosure kk) L1 l :=
  ((Q : ZMod l) * ioT io (om.om (chL y s))).val • B.Pic0Tors.push hd s.inv l x

end One

end LFunctionModPrime
end G
end PadicSections
