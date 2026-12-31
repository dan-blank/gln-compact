import ArtinConjecture.AllFields.Assembly.Induction.Descent
import ArtinConjecture.AllFields.Assembly.NullHomotopy.CayleyHamilton
noncomputable section
open CategoryTheory MonoidalCategory NumberField IsLocalRing
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ}
  {Λ : Type} [CommRing Λ] (c : Chr K N Λ) (M : Type) [AddCommGroup M] [Module Λ M]

theorem Chr.exists_op : ∃ a : MvPolynomial (Pl K × Fin N) Λ →ₐ[Λ] End (c.rep M), ∀ v i (f : c.ind M),
    (show c.ind M from (a (.X (v, i))).hom f).1 = if v ∈ c.S then 0 else hecke v i f.1 := InductionDescent₂.exists_op c M

theorem Chr.op_eq : c.op M = (c.exists_op M).choose := funext fun _ => dif_pos (c.exists_op M)

theorem Chr.op_X {v : Pl K} (hv : v ∉ c.S) (i : Fin N) (f : c.ind M) :
    (show c.ind M from (c.op M (.X (v, i))).hom f).1 = hecke v i f.1 := by
  rw [c.op_eq]; exact ((c.exists_op M).choose_spec v i f).trans (if_neg hv)

variable [Finite Λ] (χ : Chars K N Λ)

end ArtinAllFields.Top
