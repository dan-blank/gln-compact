import Mathlib
import AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.ClassesOfSets

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical LabelledCurveModuli B FrattiniFrame

def PointedCover.sp {Φ : Fa} (c : CA Φ) {Γ : Type} [Group Γ] {r s : ℕ} {H : Fin s → Subgroup Γ} {i : Φ.I} (q : PointedCover Φ Γ r s H i) : Set (Φ.UnlabelledPlace i) :=
  br Φ Γ q.μ ∪ ⋃ a, c.pl.supp (q.u a)
def prk (Φ : Fa) {i : Φ.I} {Γ : Type} [Group Γ] (μ : (Φ.X i).G →* Γ) (H : Subgroup Γ) : ℕ :=
  let Y := IntermediateField.fixedField (H.comap μ) ⊓ separableClosure (Φ.X i).L (Φ.X i).A
  letI : Algebra Φ.k Y := ((algebraMap (Φ.X i).L Y).comp (algebraMap Φ.k (Φ.X i).L)).toAlgebra
  Nat.card (Pic0Tors Φ.k Y Φ.p)
def IsSurjectiveUnramifiedAtBasePoint {Φ : Fa} {Γ : Type} [Group Γ] {r : ℕ} {H : Fin 1 → Subgroup Γ} {i : Φ.I} (q : PointedCover Φ Γ r 1 H i) : Prop :=
  Function.Surjective q.μ ∧ q.μ '' (Φ.X i).Can (Φ.l ^ Φ.b) (Φ.ζ i) (labelledOrUnlabelledPlace (q.u 0)) = {1}
def ForAllPGroupCoverClasses (P : ∀ (Φ : Fa) (c : CA Φ) (Γ : Type) [Group Γ] (r : ℕ) (C : Sp c.amb) (_ : ∀ i, PointedCover Φ Γ r 1 (fun _ => ⊥) i → C.Y i), Prop) : Prop :=
  ForAllValidFamilies fun Φ c => ∀ (Γ : Type) [Group Γ] [Finite Γ], IsPGroup Φ.l Γ → ∀ r C cl, IsCoverClassSpace c C cl → P Φ c Γ r C cl
def K1 : Prop := ForAllPGroupCoverClasses fun Φ c Γ _ r C cl => ∀ (H : Subgroup Γ) (C₁ : Sp c.amb) (cl₁ : ∀ i, PointedCover Φ Γ r 2 ![⊥, H] i → C₁.Y i), IsCoverClassSpace c C₁ cl₁ →
  ∀ π : ∀ i, C₁.Y i → C.Y i, (∀ i q₁ q, q.μ = q₁.μ → q.W 0 = q₁.W 0 → π i (cl₁ i q₁) = cl i q) → ∃ m N : ℕ, 1 ≤ m ∧
    ∀ i q, IsSurjectiveUnramifiedAtBasePoint q → ∃ γ ≤ N, prk Φ q.μ H = Φ.p ^ γ ∧ ∀ ξ : Φ.FrobeniusExponentPair i, C.fr ξ (cl i q) = cl i q →
      DworkCongruentTo Φ.p (fun j => fb (C₁.fr ξ) (π i) (j * m) (cl i q)) (1 - γ)
def K2 : Prop := ForAllPGroupCoverClasses fun Φ _ Γ _ _ C cl => ∀ rk : Subgroup Γ → ℕ, Ind C Φ.p fun i => cl i '' {q | IsSurjectiveUnramifiedAtBasePoint q ∧ ∀ H, prk Φ q.μ H = rk H}
end FixedPointSeriesCongruence
end G
end PadicSections
