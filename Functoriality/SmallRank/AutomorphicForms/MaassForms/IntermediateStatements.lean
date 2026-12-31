import Functoriality.SmallRank.Statements.MaassForms.GL2Hypotheses
import Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory
open scoped MatrixGroups ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
def IsRat (F : Type) [Field F] [NumberField F] : Prop := Function.Surjective (algebraMap ℚ F)
def nn {A : Type} [CommRing A] (x : A) : GL (Fin 2) A :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
def StArith : Prop := IsRat RatAsTotallyRealField.K ∧ ∀ (F : Type) [Field F] [NumberField F], IsRat F →
  (∀ x : F, (∀ v : Pl F, ‖toV v x‖ ≤ 1) → ∃ n : ℤ, x = n) ∧
  (∀ (n : ℤ) (N : ℕ), N ≠ 0 → (∀ v : Pl F, ‖(n : Fv F v)‖ ≤ ‖(N : Fv F v)‖) → (N : ℤ) ∣ n) ∧
  ∀ p : ℕ, p.Prime → ∃ v v₀ : Pl F, v ≠ v₀ ∧ ‖(p : Fv F v)‖ = (p : ℝ)⁻¹ ∧
    (∀ w : Pl F, w ≠ v → ‖(p : Fv F w)‖ = 1) ∧ ∀ N : ℕ, ¬ p ∣ N → ‖(N : Fv F v)‖ = 1
end MaassForm
