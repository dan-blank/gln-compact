import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.CoverAndWildPlace
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.PrimitiveModuleWeilPairing
import AnabelianGeometry.Foundations.WildCovers.Frame.Defs
import AnabelianGeometry.Foundations.FunctionFields.KummerCover.AlgebraicClosureStatements

noncomputable section

namespace PadicSections
namespace H

open PadicSections.B

structure KummerCoverData where
  k : Type
  [fk : Field k]
  [nk : NumberField k]
  FZk : Type
  [fZk : Field FZk]
  FYk : Type
  [fYk : Field FYk]
  FY : Type
  [fY : Field FY]
  [aZk : Algebra k FZk]
  [aZY : Algebra FZk FYk]
  [aYk : Algebra k FYk]
  [aY : Algebra (AlgebraicClosure k) FY]
  [aYY : Algebra FYk FY]
  act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY
  δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY
  fk0 : FZk
  yk : FYk
  xs : ℕ → HPlace k FZk
  pts : ℕ → HPlace k FYk

attribute [instance] KummerCoverData.fk KummerCoverData.nk KummerCoverData.fZk KummerCoverData.fYk KummerCoverData.fY KummerCoverData.aZk KummerCoverData.aZY KummerCoverData.aYk KummerCoverData.aY KummerCoverData.aYY


def KummerCoverData.Glob (p q m : ℕ) (Y : KummerCoverData) : Prop :=
  NumberFieldCoverData p Y.k Y.FYk Y.FY Y.act Y.δ q m Y.pts ∧
  (∀ c : Y.k, algebraMap Y.FZk Y.FYk (algebraMap Y.k Y.FZk c) = algebraMap Y.k Y.FYk c) ∧
  Y.yk ^ (q ^ m) = algebraMap Y.FZk Y.FYk Y.fk0 ∧
  IntermediateField.adjoin Y.FZk {Y.yk} = ⊤ ∧ Module.finrank Y.FZk Y.FYk = q ^ m ∧
  (∃ ζk : Y.k, IsPrimitiveRoot ζk (q ^ m) ∧
    Y.δ.σ (algebraMap Y.FYk Y.FY Y.yk) =
      algebraMap Y.FYk Y.FY (algebraMap Y.k Y.FYk ζk * Y.yk)) ∧
  (∀ a : Y.FZk, Y.δ.σ (algebraMap Y.FYk Y.FY (algebraMap Y.FZk Y.FYk a)) =
      algebraMap Y.FYk Y.FY (algebraMap Y.FZk Y.FYk a)) ∧
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ (i : ℕ) (a : Y.FZk),
    algebraMap Y.FZk Y.FYk a ∈ (Y.pts i).1 ↔ a ∈ (Y.xs (φ i)).1

def KummerCoverData.FixDim (p q m gZ : ℕ) [Fact p.Prime] (Y : KummerCoverData) : Prop :=
  2 ≤ gZ ∧ IsGenus Y.k Y.FZk (gZ : ℤ) ∧
    ∀ (g : ℕ) (φ : TateMod (AlgebraicClosure Y.k) Y.FY p ≃+ (Fin g × Bool → ℤ_[p]))
      (ρ : AbsGaloisGroup Y.k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
      (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup Y.k →* ℤ_[p]ˣ),
      CutTate p g Y.k Y.FY Y.act Y.δ φ ρ Dt χ → ∀ m', m' ≤ m →
        Module.finrank (PadicAlgCl p)
          (LinearMap.ker (Matrix.toLin' (PadicAlgClMatrix Dt) ^ (q ^ m') - 1)) = (2 * gZ - 2) * q ^ m' + 2

def KummerCoverData.Good (p q m gZ : ℕ) [Fact p.Prime] (Y : KummerCoverData) : Prop :=
  Y.Glob p q m ∧ Y.FixDim p q m gZ

end H
end PadicSections
