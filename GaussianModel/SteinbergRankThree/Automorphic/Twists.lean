import GaussianModel.SteinbergRankThree.Statement
import GaussianModel.SteinbergRankThree.Automorphic.Defs
import GaussianModel.Foundations.Hecke.Characters

namespace SteinbergRankThree.Analysis

open NumberField Filter GaussianFoundations.HeckeCharacters₂ SteinbergRankThree.Statement
open GaussianFoundations.Ideles (atFin)

variable {F : Type} [Field F] [NumberField F] {v : Place F} {χ : IdeleClassGroup (𝓞 F) F →ₜ* Circle}

theorem charAt_eq {z : ℂ} (h : ∀ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) → pull χ (atFin v ϖ) = z) : charAt v χ = z := by
  obtain ⟨ϖ, e⟩ := exists_uniformizer v
  unfold charAt; split_ifs with k
  exacts [(k.choose_spec ϖ e).symm.trans (h ϖ e), (k ⟨z, h⟩).elim]

@[simp] theorem charAt_one : charAt v 1 = 1 := charAt_eq fun _ _ => rfl

theorem exists_charAt (ψ : Hecke F) : ∃ χ, ∀ᶠ v in cofinite, charAt v χ = ψ.χ v.asIdeal :=
  ((sameCharacters F).2.1 ψ).imp fun _ h => (Ideal.finite_factors ψ.ne_bot).eventually_cofinite_notMem.mono fun v n =>
    charAt_eq fun ϖ => h.1 v ϖ (coprime_iff.2 n)

end SteinbergRankThree.Analysis
