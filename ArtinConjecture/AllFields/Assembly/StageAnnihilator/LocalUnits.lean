import ArtinConjecture.AllFields.IwahoriLevel.Membership
import ArtinConjecture.AllFields.Assembly.NullHomotopy.CayleyHamilton
noncomputable section
open CategoryTheory Topology
namespace ArtinAllFields.Top.StageAnnihilator
open Loc
variable {F Λ : Type} [NormedField F] [CommRing Λ] {A U U' : Subgroup Fˣ} {ϖ : Fˣ}

theorem pow_sub_one_mem {M : Ideal Λ} {p : ℕ} (hp : (p : Λ) ∈ M) {x : Λ} (h : x - 1 ∈ M) (n : ℕ) : x ^ p ^ n - 1 ∈ M ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_mul, ← mul_geom_sum]
    refine Ideal.mul_mem_mul ih (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    simpa [Ideal.Quotient.eq.2 h] using Ideal.Quotient.eq_zero_iff_mem.2 hp

end ArtinAllFields.Top.StageAnnihilator
