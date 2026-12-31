module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination.GradedIdeal
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination.PowerSubstitution

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.Elimination
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep dep' : ι → ℕ} {K : Type} [Field K]

def bot (h0 : ∀ l, 1 ≤ dep l) (l : ι) : Var dep := ⟨(l, 0), h0 l⟩

theorem deg_up_bot (h0 : ∀ l, 1 ≤ dep l) (a : ι →₀ ℕ) :
    deg p 1 (up (bot h0) (fun l => p ^ (dep l - 1)) a) =
      (Finsupp.weight (1 : ι → ℕ) a : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (weight_up (w := 1) (fun l => ?_) a).trans ?_
  · have hd : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (h0 l)]
    simp only [Pi.one_apply, one_mul, dv, bot, Nat.cast_pow]
    rw [hd, zero_add, pow_one]
    field_simp
  · simp [Finsupp.weight_apply, Finsupp.sum]

omit [Fact p.Prime] in
theorem uni_coeff {A : Type} [CommRing A] (v : Var dep) : (uni p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [uni, WittVector.coeff_mk, v.2, dite_true]
  rfl

variable {h : ∀ l, dep' l ≤ dep l} {φ : O K dep' →ₐ[K] O K dep}

end AbcFoundations.WittJets.WittPolynomials.Elimination
