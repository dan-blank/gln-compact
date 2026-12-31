import GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.OrthogonalEigenvalues

namespace SteinbergRankThree.Full.Cases

open Automorphic ComplexConjugate Filter
open AutomorphicGLn.Statement (RationalCuspForms)

variable {G : Type} [Group G] [TopologicalSpace G] {frob : ℕ → G} {η χ ω Φ : G → ℂ} {n : ℕ} {α β : ℕ → Multiset ℂ} {x : ℕ → ℂ}
  {Q : RationalCuspForms} {π σ : Q.Form}

def IsTwist (x : ℕ → ℂ) (α β : ℕ → Multiset ℂ) : Prop := ∀ᶠ p in large, β p = (α p).map (x p * ·)

theorem IsTwist.sum (h : IsTwist x α β) : ∀ᶠ p in large, (β p).sum = x p * (α p).sum :=
  Eventually.mono h fun p e => by rw [e, Multiset.sum_map_mul_left, Multiset.map_id']

theorem IsTwist.tame (h : IsTwist x α β) (u : ∀ p, ‖x p‖ = 1) (t : Tame α) : Tame β := by
  filter_upwards [h, h.sum, t] with p e s t
  rw [s, e, Multiset.forall_mem_map_iff]
  simpa only [norm_mul, u, one_mul] using t

variable (H : Q.RationalCuspFormHypotheses) (tame : Tame (Q.α π))
include H tame

theorem density_square : Density (fun p => ‖(Q.α π p).sum‖ ^ 2) 1 :=
  (orthogonal H tame tame).of_eq (by simp [Complex.mul_conj, Complex.sq_norm]) (by simp)

theorem orthogonal_sum {l : Multiset Q.Form} (out : π ∉ l) (le : ∀ᶠ p in large, ∀ z ∈ Q.params l p, ‖z‖ ≤ 1) :
    Density (fun p => ((Q.α π p).sum * conj (Q.params l p).sum).re) 0 := by
  induction l using Multiset.induction with
  | empty => simpa using Density.const 0
  | cons σ l k =>
    rw [Multiset.mem_cons, not_or] at out
    simp only [AutomorphicGLn.Converse.Rational.params_cons, Multiset.mem_add, or_imp, forall_and, eventually_and] at le
    exact ((orthogonal H tame (tame_of_le le.1)).add (k out.2 le.2)).of_eq
      (by simp only [AutomorphicGLn.Converse.Rational.params_cons, Multiset.sum_add, map_add, mul_add, Complex.add_re, implies_true]) (by simp [out.1])

variable (twist : ∀ χ : G → ℂ, IsChar 1 χ → ∃ σ, IsTwist (fun p => χ (frob p)) (Q.α π) (Q.α σ))
include twist

theorem exists_twist (h : IsChar 1 η) (cube : ∀ g, η g ^ 3 = 1) (c : IsChar 1 χ) (t : Tame (Q.α σ))
    (small : Small frob (fun p => (Q.α π p).sum) η fun p => χ (frob p) * (Q.α π p).sum - (Q.α σ p).sum) :
    ∃ j : ℕ, IsTwist (fun p => χ (frob p) * η (frob p) ^ j) (Q.α π) (Q.α σ) := by
  classical
  choose τ e using fun j => twist _ (c.mul (isChar_pow h j))
  suffices ∃ j, τ j = σ by obtain ⟨j, rfl⟩ := this; exact ⟨j, e j⟩
  by_contra! ne
  have k (j) := (e j).tame (fun p => (c.mul (isChar_pow h j)).norm_eq _) tame
  have sum {σ} (t : Tame (Q.α σ)) := ((orthogonal H (k 0) t).add (orthogonal H (k 1) t)).add (orthogonal H (k 2) t)
  refine absurd ((sum (k 0)).unique ((sum t).near (((Density.const 1).add (density_square H tame)).smul 6) fun ε o => ?_))
    (by simp only [ne, ite_true, ite_false, add_zero]; positivity)
  filter_upwards [small ε o, (e 0).sum, (e 1).sum, (e 2).sum] with p small e₀ e₁ e₂
  simp only [← Complex.add_re, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (le_of_eq_of_le (b := ‖(1 + η (frob p) + η (frob p) ^ 2) * (χ (frob p) * (Q.α π p).sum) *
    conj (χ (frob p) * (Q.α π p).sum - (Q.α σ p).sum)‖) (congrArg _ (by simp [e₀, e₁, e₂]; ring)) ?_)
  obtain ⟨m, e⟩ | e := cubic_cases (cube (frob p))
  · simp only [e, norm_mul, c.norm_eq, Complex.norm_conj, Complex.norm_real, Real.norm_ofNat]
    grw [small m]
    linarith [show 0 ≤ ε * (‖(Q.α π p).sum‖ - 1 / 2) ^ 2 by positivity]
  · simp only [e, zero_mul, norm_zero]; positivity

end SteinbergRankThree.Full.Cases
