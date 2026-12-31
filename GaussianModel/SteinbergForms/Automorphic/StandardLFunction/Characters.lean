import GaussianModel.SteinbergRankThree.Automorphic.Twists
import GaussianModel.Foundations.Ideles.Main
import GaussianModel.RankTwo.Automorphic.Measure.Poisson.StandardCharacter
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.NormTrace
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section
namespace SteinbergForms.Analysis.Standard
open NumberField GaussianFoundations.Ideles Filter
open GaussianFoundations.HeckeCharacters₂ (pull coprime_iff finite_pow)
open GaussianFoundations.Statement (Hecke)
open SteinbergRankThree.Statement (charAt)
open SteinbergRankThree.Analysis (charAt_eq)
open Automorphic.Tate (psi)
open scoped FourierTransform

variable {F : Type} [Field F] [NumberField F] {v : Place F} {χ χ' : Class F →ₜ* Circle} {M : ℕ}

theorem norm_one_add (b : 𝓞 F) : ∃ r : ℤ, Algebra.norm ℤ (1 + M * b) = 1 + Algebra.trace ℤ _ b * M + r * M ^ 2 := by
  simpa using Algebra.norm_one_add_smul (M : ℤ) b

theorem norm_congr {a : 𝓞 F} (h : a - 1 ∈ Ideal.span {(M : 𝓞 F)}) : (Algebra.norm ℤ a : ZMod M) = 1 := by
  obtain ⟨b, e⟩ := Ideal.mem_span_singleton.1 h
  obtain ⟨r, k⟩ := norm_one_add (M := M) b
  simp [eq_add_of_sub_eq' e, k]

theorem isCoprime_nat {𝔞 : Ideal (𝓞 F)} : IsCoprime 𝔞 (.span {(M : 𝓞 F)}) ↔ 𝔞.absNorm.Coprime M := by
  rw [Ideal.isCoprime_iff_exists]
  refine ⟨fun ⟨a, p, b, q, e⟩ => ?_, fun c => ?_⟩
  · have := map_dvd (Int.castRingHom (ZMod M)) (Ideal.absNorm_dvd_norm_of_mem p)
    rw [eq_intCast, eq_intCast, norm_congr (by simpa [← e] using q), Int.cast_natCast] at this
    exact (ZMod.isUnit_iff_coprime ..).1 (isUnit_of_dvd_one this)
  · obtain ⟨a, b, e⟩ := c.cast (R := 𝓞 F)
    exact ⟨_, 𝔞.mul_mem_left a 𝔞.absNorm_mem, _, Ideal.mem_span_singleton'.2 ⟨b, rfl⟩, e⟩

theorem norm_nat_eq_one : ‖(M : v.adicCompletion F)‖ = 1 ↔ (pnorm v).Coprime M := by
  rw [← isCoprime_nat, coprime_iff, Ideal.dvd_span_singleton, ← norm_int_lt_iff, not_lt, ← (norm_nat_le v M).ge_iff_eq]
  simp only [map_natCast]

variable (F)

end SteinbergForms.Analysis.Standard
