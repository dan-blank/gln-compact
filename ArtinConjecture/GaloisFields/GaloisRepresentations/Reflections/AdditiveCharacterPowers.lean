import ArtinConjecture.GaloisFields.GaloisRepresentations.Reflections.GoodElements
import ArtinConjecture.GaloisFields.Statements.ResidualImage.AbsoluteIrreducibility

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.ReflectionExistence
open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.b1_b23

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem k_le_K (d9 : I9 d8) : d2.k ≤ d9.K := (le_sup_right : d2.k ≤ d1.L ⊔ d2.k).trans (le_sup_left.trans le_sup_left)

theorem additive_on_gal_pow {E : Fld} {lam : AbsGaloisRat → ℚ_[p]} (hl : ∀ x ∈ Gal E, ∀ y ∈ Gal E, lam (x * y) = lam x + lam y)
    {h : AbsGaloisRat} (hh : h ∈ Gal E) (n : ℕ) : lam (h ^ n) = (n : ℚ_[p]) * lam h := by
  induction n with
  | zero => simp [galHom_one hl]
  | succ n ih => rw [pow_succ, hl _ (pow_mem hh n) _ hh, ih]; push_cast; ring

end ArtinGaloisProofs.ReflectionExistence
