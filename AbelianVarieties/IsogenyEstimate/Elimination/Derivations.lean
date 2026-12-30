import AbelianVarieties.IsogenyEstimate.Elimination.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.DerivationExtension
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Derivations
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Heights

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.E.DerivationWeightChain

open MvPolynomial

noncomputable section

variable {Kf : Type} [Field Kf] [CharZero Kf]

theorem chain {R : Type*} [CommSemiring R] [Algebra R Kf] (d : Derivation ℚ Kf Kf)
    (hd : ∀ r : R, d (algebraMap R Kf r) = 0) (η : Fin 10 → Kf) (G : MvPolynomial (Fin 10) R) :
    d (aeval η G) = ∑ j, aeval η (pderiv j G) * d (η j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [hd]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h1 : ∀ j, aeval η (pderiv j (p * X n)) * d (η j) =
        η n * (aeval η (pderiv j p) * d (η j)) + aeval η p * (if n = j then d (η j) else 0) := by
      intro j
      rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X, Pi.single_apply]
      split_ifs <;> simp only [map_one, map_zero] <;> ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hp, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), map_mul, aeval_X,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

end

end IsogenyEstimate.E.DerivationWeightChain
