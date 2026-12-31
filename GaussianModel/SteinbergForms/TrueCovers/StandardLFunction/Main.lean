import GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.AdelicMatrixComponents
import GaussianModel.SteinbergForms.Automorphic.StandardLFunction.UnitaryEulerProduct
import GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Characters
import GaussianModel.RankTwo.Automorphic.Measure.Poisson.BasicFunctions
import GaussianModel.SteinbergForms.Statement.Algebra
import GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.HeckeCharacter
import GaussianModel.SteinbergForms.TrueCovers.Defs
import GaussianModel.SteinbergForms.Automorphic.Coefficient
import GaussianModel.SteinbergRankThree.Automorphic.CompactImage.PeterWeyl
import GaussianModel.SteinbergForms.Automorphic.Landau
import GaussianModel.SteinbergRankThree.Automorphic.Covers.EulerFactors
import GaussianModel.SteinbergRankThree.Automorphic.CompactImage.Equidistribution
import GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.OpenSubgroup
import GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations
import GaussianModel.LanglandsGroup.AutomorphicForms.GL1
import GaussianModel.LanglandsGroup.Models.Transfer
import GaussianModel.LanglandsGroup.Models.MatrixModel
import GaussianModel.Foundations.Motives.Conductors.EulerFactors
import GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.InducedCharacters

noncomputable section
namespace SteinbergForms.Actual.Linear
open Filter Finset Analysis Analysis.Standard
open GaussianFoundations.Ideles (Place pnorm Class eventually_norm_nat)
open GaussianFoundations.HeckeCharacters₂ (Power)
open Automorphic.Local (powerSum values)
open SteinbergRankThree.Statement (charAt)
open RamanujanBound.Statement (IsCuspForm HasSatake)

section
variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem exists_modulus {P : Place E → Prop} (h : ∀ᶠ v in cofinite, P v) : ∃ N ≠ 0, ∀ v, (pnorm v).Coprime N → P v :=
  (GaussianFoundations.Ideles.exists_nat_small (eventually_cofinite.1 h).toFinset fun _ => one_pos).imp fun _ => .imp_right fun l v c =>
    not_not.1 fun k => (l v ((eventually_cofinite.1 h).mem_toFinset.2 k)).ne (norm_nat_eq_one.2 c)

instance infinite_place : Infinite (Place E) := ⟨fun _ => by
  obtain ⟨N, z, h⟩ := exists_modulus (E := E) (P := fun _ => False) (by simp)
  obtain ⟨p, l, prime⟩ := Nat.exists_infinite_primes (N + 1)
  have := Fact.mk prime.one_lt
  obtain ⟨𝔪, max, le⟩ := Ideal.exists_le_maximal (.span {(p : NumberField.RingOfIntegers E)}) fun e => by simpa using norm_congr (F := E) (M := p) (a := 0) (e ▸ trivial)
  let v : Place E := ⟨𝔪, max.isPrime, ne_bot_of_le_ne_bot (by simpa using prime.ne_zero) le⟩
  exact h v (((Nat.coprime_of_lt_prime z l prime).pow_left _).coprime_dvd_left ((Ideal.absNorm_dvd_absNorm_of_le le).trans (Ideal.absNorm_span_natCast p).dvd))⟩

structure IsTempered {k : ℕ} (φ : RamanujanBound.Cusp.GA k E → ℂ) (α : Place E → Fin k → ℂ) : Prop where
  cusp : IsCuspForm φ
  eigen : ∀ᶠ v in cofinite, HasSatake v φ (α v)
  norm : ∀ᶠ v in cofinite, ∀ i, ‖α v i‖ = 1

end

end SteinbergForms.Actual.Linear
