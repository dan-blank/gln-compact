import ArtinConjecture.AllFields.Assembly.StageAnnihilator.FreeTorusAction
import ArtinConjecture.AllFields.Assembly.StageAnnihilator.WeylAction
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Topology Function
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top.StageAnnihilator
open InductionDescent₂
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ} {Λ : Type} [CommRing Λ]
variable {J : Type} [Fintype J] {S₀ : Finset (Pl K)} {A₀ U : ∀ v : Pl K, Subgroup (Fv K v)ˣ} {χ χ₀ : Chars K N Λ} {w : J ↪ Pl K}

variable (S A S₀ A₀ χ χ₀ w) in
structure Over : Prop where
  sub : S₀ ⊆ S
  new : ∀ v ∈ S, v ∉ S₀ → v ∈ Set.range w ∧ χ v = 1
  old : ∀ v ∈ S₀, v ∉ Set.range w ∧ A v = A₀ v ∧ χ v = χ₀ v

theorem Over.notMem (H : Over S A S₀ A₀ χ χ₀ w) (j) : w j ∉ S₀ := fun m => (H.old _ m).1 ⟨j, rfl⟩
variable (S A S₀ A₀ χ χ₀ w) in
structure Deep : Prop extends Over S A S₀ A₀ χ χ₀ w where
  mem : ∀ j, w j ∈ S
  deep : ∀ j, Loc.IsDeep Λ (A (w j))

theorem Deep.triv (H : Deep S A S₀ A₀ χ χ₀ w) (j) : χ (w j) = 1 := (H.new _ (H.mem j) (H.notMem j)).2

namespace SchwartzModule₂
variable {B V : Type} [CommRing B] [Algebra Λ B] [AddCommGroup V] [Module Λ V] [Module B V] [IsScalarTower Λ B V] (X : SchwartzModule₂ S A χ B V)
  (H : Deep S A S₀ A₀ χ χ₀ w)

variable (w) in
def Iwahori (v : V) : Prop := ∀ t : ∀ j, Fin N → (Fv K (w j))ˣ, (∀ j i, t j i ∈ Loc.units (Fv K (w j))) →
  ∀ g, X.ι v (g * (fac N w).loc fun j => Loc.diag (t j)) = X.ι v g

include H
end SchwartzModule₂
end ArtinAllFields.Top.StageAnnihilator
