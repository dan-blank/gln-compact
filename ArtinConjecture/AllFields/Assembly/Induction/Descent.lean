import ArtinConjecture.AllFields.Assembly.Induction.HeckeOperators
import ArtinConjecture.AllFields.Assembly.Induction.Flatness
import ArtinConjecture.AllFields.Assembly.Induction.Retracts
noncomputable section
open CategoryTheory MonoidalCategory NumberField IsLocalRing Topology
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top.InductionDescent₂
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ}
  {R Λ Λ' : Type} [CommRing R] [CommRing Λ] [CommRing Λ'] {M M' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ' M']

section
variable {c : Chr K N Λ} {c' : Chr K N Λ'} (T T' : MvPolynomial (Pl K × Fin N) Λ) (f : c.ind M)
def act : c.ind M := (c.op M T).hom f

theorem act_eq : act T f = ((exists_op c M).choose T).hom f := by rw [act, Chr.op, dif_pos (exists_op c M)]
theorem act_mul : act (T * T') f = act T (act T' f) := by simp only [act_eq, map_mul]; rfl
theorem act_C (a : Λ) : act (.C a) f = a • f := by rw [act_eq, MvPolynomial.algHom_C]; rfl
end

end ArtinAllFields.Top.InductionDescent₂
