import Mathlib
import AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.PointPairs

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsChi2

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT FibPtsW FibPtsW2 FibPtsW3 FibPtsFib
  TeichmuellerIterate AlgebraMapIterate FibPtsChi Classical

section Pair
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
  (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (q : ℕ) (hq : q = Nat.card k) (n : ℕ)
  (F2 : ℕ) (hQ2 : q ^ (2 * n) = p ^ F2) (κ : ℕ) (hκ : 1 ≤ κ) (Fs : Finset k)
  (Fb : Polynomial (Polynomial k))

def HS (Q : ℕ) : Set (LevelAdjoinRootRing om q κ Fs Fb →+* AlgebraicClosure k) :=
  {χ | (∀ a : k, χ (algebraMap (WittLevelRing om q κ) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k (AlgebraicClosure k) a) ∧
    χ (yk om q κ Fs Fb) ^ Q = χ (yk om q κ Fs Fb) ∧ χ (levelAdjoinedRoot om q κ Fs Fb) ^ Q = χ (levelAdjoinedRoot om q κ Fs Fb)}

def Psi (ev : A0k om (q ^ (2 * n)) κ Fs →+* WittLevelRing om (q ^ (2 * n)) κ)
    (x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))) →ₐ[WittLevelRing om (q ^ (2 * n)) κ]
      WittLevelRing om (q ^ (2 * n)) κ) : LevelAdjoinRootRing om q κ Fs Fb →+* AlgebraicClosure k :=
  ((truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ).comp (x : _ →+* _)).comp
    (fibreSpecialization (ev.comp (i0 om q (2 * n) κ Fs)) (LevelPolynomialLift om q κ Fs Fb))

variable (ev : A0k om (q ^ (2 * n)) κ Fs →+* WittLevelRing om (q ^ (2 * n)) κ) (z : WittLevelRing om (q ^ (2 * n)) κ)
  (hz1 : ev (yA _ _) = z) (hz2 : ∀ r, ev (algebraMap _ (A0k om (q ^ (2 * n)) κ Fs) (C r)) = r)

include hq hz1 hz2 in
theorem Psi_std (x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))) →ₐ[WittLevelRing om (q ^ (2 * n)) κ]
      WittLevelRing om (q ^ (2 * n)) κ) (a : k) :
    Psi om hadd q n F2 hQ2 κ hκ Fs Fb ev x (algebraMap (WittLevelRing om q κ) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k _ a :=
  pair_std om hadd q hq κ hκ (2 * n) F2 hQ2 Fs Fb ev z hz1 hz2 x a

end Pair

end FibPtsChi2
end G
end PadicSections
