import GaussianModel.Foundations.Statement.GaloisExtensions
import GaussianModel.Foundations.Motives.Reductions.Main
import GaussianModel.Foundations.Motives.ClassicalTheorems.Main
import GaussianModel.Foundations.Motives.Reductions.Measurable
import GaussianModel.Foundations.Integers.LocalDistance
import GaussianModel.Foundations.Integers.Covers
import GaussianModel.Foundations.CompactLieGroups.Basic
import GaussianModel.Foundations.CompactLieGroups.Exponential

namespace GaussianFoundations.Motives.Tests
open Filter Topology MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}

open scoped Matrix.Norms.Frobenius in
theorem lie_iff_matrices : Z.Lie ↔ ∃ (n : ℕ) (ρ : Z.ker →* Matrix (Fin n) (Fin n) ℂ), Continuous ρ ∧ Function.Injective ρ :=
  Integers.lie_iff.trans ⟨fun h => have : Lie.IsLie Z.ker := ⟨h⟩; let ⟨n, ρ, c, _, i⟩ := Lie.exists_faithful (G := Z.ker); ⟨n, ρ, c, i⟩,
    fun ⟨_, ρ, c, i⟩ => Galois.noSmallSubgroups_of_injective ρ c i⟩

end GaussianFoundations.Motives.Tests
