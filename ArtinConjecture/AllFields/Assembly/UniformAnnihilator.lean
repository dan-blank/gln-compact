import ArtinConjecture.AllFields.Assembly.Induction.CoefficientModules
import ArtinConjecture.AllFields.Assembly.Chart
import ArtinConjecture.AllFields.IwahoriLevel.SchwartzFramedFlags
import ArtinConjecture.AllFields.Assembly.StageAnnihilator.SchwartzChart
import ArtinConjecture.AllFields.Assembly.StageAnnihilator.LocalUnits
noncomputable section
open CategoryTheory MonoidalCategory NumberField IsLocalRing
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ}
  {p : ℕ} [Fact p.Prime] {Y O : Type} [CommRing Y] [IsLocalRing Y] [IsNoetherianRing Y] [IsAdicComplete (maximalIdeal Y) Y]
  [Finite (ResidueField Y)] [Algebra ℤ_[p] Y] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[p] O]
  [Module.Finite ℤ_[p] O]

structure IsSpec {R : Subalgebra ℤ_[p] Y} (r : R →ₐ[ℤ_[p]] O) : Prop where
  p_mem : (p : Y) ∈ maximalIdeal Y
  closed : ∀ y, (∀ m : ℕ, ∃ x ∈ R, y - x ∈ maximalIdeal Y ^ m) → y ∈ R
  cont : ∀ j : ℕ, ∃ m : ℕ, ∀ x : R, (x : Y) ∈ maximalIdeal Y ^ m → (p : O) ^ j ∣ r x

variable (K p) in
structure Aux (J : Type) where
  w : J ↪ Pl K
  ϖ : ∀ j, (Fv K (w j))ˣ
  τ : ∀ j, Loc.units (Fv K (w j))
  unif : ∀ j, Loc.IsUniformizer (ϖ j)
  gen : ∀ j u, u ^ p ≠ τ j

end ArtinAllFields.Top
