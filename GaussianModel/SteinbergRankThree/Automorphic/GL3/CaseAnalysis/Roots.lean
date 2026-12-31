import GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.DirichletDensity
import GaussianModel.SteinbergRankThree.Automorphic.GL3.Statement
import GaussianModel.SteinbergRankThree.Automorphic.Defs
import GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.FrobeniusChoice
import GaussianModel.Foundations.Theta.Rational
import GaussianModel.Foundations.Hecke.Characters

namespace SteinbergRankThree.Full.Cases

open ComplexConjugate Filter Maass.Legs Automorphic.Tower SteinbergRankThree.Full.Statement
open Analysis (Place pnorm Hecke IsUnitary)

variable {K : Type} [Field K] [NumberField K]

theorem large_eq : large = map (pnorm : Place ℚ → ℕ) cofinite := by
  have e := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).bijective
  rw [large, ← e.1.tendsto_cofinite.antisymm e.2.le_map_cofinite, map_map, funext GaussianFoundations.Theta.pnorm_rat]; rfl

theorem large_place {P : ℕ → Prop} : (∀ᶠ p in large, P p) ↔ ∀ᶠ v : Place ℚ in cofinite, P (pnorm v) := large_eq ▸ .rfl

theorem isCharacter_iff {χ : Place K → ℂ} : IsCharacter χ ↔ ∃ ψ : Hecke K, ∀ᶠ v in cofinite, χ v = ψ.χ v.asIdeal := by
  have good (ψ : Hecke K) : ∀ᶠ v : Place K in cofinite, IsCoprime v.asIdeal ψ.𝔪 :=
    (Ideal.finite_factors ψ.ne_bot).eventually_cofinite_notMem.mono fun _ => GaussianFoundations.HeckeCharacters₂.coprime_iff.2
  obtain ⟨a, b, -⟩ := GaussianFoundations.HeckeCharacters₂.sameCharacters K
  refine ⟨fun ⟨ξ, h⟩ => (a ξ).imp fun ψ e => ?_, fun ⟨ψ, h⟩ => (b ψ).imp fun ξ e => ?_⟩ <;> filter_upwards [h, good ψ] with v h c
  · exact (GaussianFoundations.HeckeCharacters₂.exists_uniformizer v).elim fun ϖ u => (h ϖ u).trans (e.1 v ϖ c u)
  · exact fun ϖ u => h.trans (e.1 v ϖ c u).symm

variable {t : Multiset ℂ} {β : Fin 3 → ℂ} {x z : ℂ} {n : ℕ}

end SteinbergRankThree.Full.Cases
