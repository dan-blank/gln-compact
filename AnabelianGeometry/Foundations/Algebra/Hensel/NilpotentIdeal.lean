import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace HenselNilpotentIteration

open Polynomial

private lemma iter_mem {B : Type} [CommRing B] (I : Ideal B) (F : B[X]) (a : B)
    (ha : F.eval a ∈ I) (k : ℕ) : F.newtonMap^[k] a - a ∈ I := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp_apply, newtonMap_apply]
    have h1 : F.eval (F.newtonMap^[k] a) - F.eval a ∈ I := by
      obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (F.newtonMap^[k] a) a F
      rw [hc]; exact I.mul_mem_right _ ih
    have h2 : F.eval (F.newtonMap^[k] a) ∈ I := by
      simpa using I.add_mem h1 ha
    have h3 : aeval (F.newtonMap^[k] a) F ∈ I := by
      simpa [coe_aeval_eq_eval] using h2
    have : F.newtonMap^[k] a - Ring.inverse (aeval (F.newtonMap^[k] a) (derivative F)) *
        aeval (F.newtonMap^[k] a) F - a =
        (F.newtonMap^[k] a - a) - Ring.inverse (aeval (F.newtonMap^[k] a) (derivative F)) *
        aeval (F.newtonMap^[k] a) F := by ring
    rw [this]
    exact I.sub_mem ih (I.mul_mem_left _ h3)

end HenselNilpotentIteration
end G
end PadicSections
