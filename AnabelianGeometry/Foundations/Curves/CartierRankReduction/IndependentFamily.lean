import Mathlib
import AnabelianGeometry.Foundations.Curves.CartierRankReduction.CommonIndependentFamily
import AnabelianGeometry.Foundations.Curves.CartierRankReduction.IndependentReductions

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem linearIndependent_frobenius_pow {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] {p : ℕ}
    [CharP F p] (hp : p.Prime) {ι : Type} [Fintype ι] (x : ι → F) (E : ℕ)
    (hx : LinearIndependent Ω x) : LinearIndependent Ω (fun i => x i ^ p ^ E) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Fintype.linearIndependent_iff] at hx ⊢
  intro g hg i
  have hq : p ^ E ≠ 0 := pow_ne_zero E hp.ne_zero
  choose r hr using fun j => IsAlgClosed.exists_pow_nat_eq (g j) (Nat.pos_of_ne_zero hq)
  have h1 : (∑ j, r j • x j) ^ p ^ E = 0 := by
    rw [sum_pow_char_pow]; simp only [smul_pow, hr]; exact hg
  have h2 := (pow_eq_zero_iff hq).1 h1
  rw [← hr i, hx r h2 i, zero_pow hq]

end PadicSections.G.Mv
