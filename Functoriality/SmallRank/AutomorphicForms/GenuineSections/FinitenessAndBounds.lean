import Functoriality.SmallRank.AutomorphicForms.GenuineSections.Levels
import Functoriality.SmallRank.LFunctions.Unfolding.ContragredientInvolution
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E4
open AdelicSymplecticBasics GlobalWeilRepresentation AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
  {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
abbrev CoverMaximalCompact (C : SemilocalMetaplecticCovers ψ n) (M : Mps ψ n) : Set (AdelicMetaplecticGroup C M) := {k | prH C M k ∈ AdelicMaximalCompactSp S0 n}
abbrev CompactTranslateSpan (f : AdelicMetaplecticGroup C M → ℂ) := Submodule.span ℂ ((fun k => rt k f) '' CoverMaximalCompact C M)
theorem translate_expansion_bounded (h : GenFn C M f) [FiniteDimensional ℂ (CompactTranslateSpan f)] {S : Set (AdelicMetaplecticGroup C M)} (hS : S ⊆ CoverMaximalCompact C M) :
    ∃ (m : ℕ) (t : Fin m → S) (c : Fin m → AdelicMetaplecticGroup C M →₀ ℂ) (B : ℝ), 0 ≤ B ∧ ∀ k ∈ S,
      rt k f = ∑ j, ((c j).sum fun x a => a * f (x * k)) • rt (t j).1 f ∧
      ∀ j, ‖(c j).sum fun x a => a * f (x * k)‖ ≤ B := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : S => rt k.1 f)) :=
    Submodule.finiteDimensional_of_le (S₂ := CompactTranslateSpan f) (Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩; exact ⟨_, hS k.2, rfl⟩))
  obtain ⟨m, t, c, hc⟩ := exists_lagrange_dual_expansion fun k : S => rt k.1 f
  choose B h0 hB using fun x : AdelicMetaplecticGroup C M => GenFn.bdd h (isCompact_adelicMaximalCompact.image (continuous_const_mul (prH C M x)))
  have p : ∀ j, 0 ≤ ∑ x ∈ (c j).support, ‖c j x‖ * B x := fun j =>
    Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (h0 x)
  refine ⟨m, t, c, ∑ j, ∑ x ∈ (c j).support, ‖c j x‖ * B x, Finset.sum_nonneg fun j _ => p j,
    fun k hk => ⟨hc _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩), fun j => ?_⟩⟩
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => p j) (Finset.mem_univ j))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB x _ ⟨_, hS hk, (metaplecticProjection_mul _ _).symm⟩) (norm_nonneg _)
end SymplecticTransfer.E4
