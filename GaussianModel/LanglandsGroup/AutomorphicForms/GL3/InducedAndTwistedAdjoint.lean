import GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations
import GaussianModel.Foundations.Motives.Arithmetic.RegularRepresentation
import GaussianModel.Foundations.Motives.ArtinInduction.GeometricProgressions
import GaussianModel.Foundations.Motives.Reductions.Tower

namespace LanglandsGroupTheory.RankThree
open GaussianFoundations GaussianFoundations.Integers Filter LanglandsGroupTheory.Statement
open GaussianFoundations.Ideles (Place pnorm)
open Maass.Legs (primesAbove eventually_primesAbove)

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {d : ℕ} {γ : ℕ → Multiset ℂ}

theorem roots_of_traces {A : Matrix (Fin d) (Fin d) ℂ} {t : Multiset ℂ} (h : ∀ j : ℕ, (A ^ j).trace = (t.map (· ^ j)).sum) : A.charpoly.roots = t :=
  Motives.Arithmetic.eq_of_power_sums fun j => (Motives.Induction.trace_pow A j).symm.trans (h j)

theorem charpoly_of_isConj {a b : Matrix.unitaryGroup (Fin d) ℂ} (h : IsConj a b) : b.1.charpoly = a.1.charpoly := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  rw [Submonoid.coe_mul, Matrix.charpoly_mul_comm, ← Submonoid.coe_mul, inv_mul_cancel_left]

theorem pnorm_rat {p} {v : Place ℚ} (m : v ∈ primesAbove ℚ p) : pnorm v = p := by
  obtain ⟨f, a, b, e⟩ := Maass.Legs.exists_pnorm_eq_pow (Maass.Legs.mem_primesAbove.1 m)
  obtain rfl : f = 1 := by rw [Module.finrank_self] at b; omega
  exact e.trans (pow_one _)

theorem represents_rat {β : Place ℚ → Multiset ℂ} (h : Represents Θ β) (ρ : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ)
    (k : ∀ᶠ p : Nat.Primes in cofinite, ∃ z, IsFrobenius N p z ∧ (ρ z).1.charpoly.roots = γ p) : Represents Θ fun v : Place ℚ => γ (pnorm v) := by
  obtain ⟨⟨Y, M⟩, ⟨⟨Λ⟩, -⟩, le⟩ := (h.eventually.and (Maass.Legs.eventually_le_covers N)).exists
  obtain ⟨f, r⟩ := Maass.Legs.exists_restricts M N le
  refine ⟨Y, M, Λ, d, (ρ.comp f).comp ⟨Λ.group.subtype, continuous_subtype_val⟩, eventually_primesAbove.1 ?_⟩
  filter_upwards [k, eventually_conj N ρ Motives.Local.noSmall_unitary] with p ⟨z, frob, e⟩ conj v m u ⟨_, q, θ, n, frob', pow⟩
  obtain rfl : q = p := Subtype.ext ((pnorm_rat n).symm.trans (pnorm_rat m))
  rw [primeDegree, pnorm_rat m, ArithmeticFunction.cardFactors_apply_prime q.2, pow_one] at pow
  obtain ⟨g, c⟩ := conj z _ frob (frob'.restrict r)
  rw [pnorm_rat m, ← e]
  exact congrArg _ (charpoly_of_isConj (isConj_iff.2 ⟨ρ g, by simpa [← pow] using! c.symm⟩))

end LanglandsGroupTheory.RankThree
