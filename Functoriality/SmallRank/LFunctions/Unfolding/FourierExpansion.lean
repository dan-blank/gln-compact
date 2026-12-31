import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.WeilRepresentation
import Functoriality.SmallRank.AutomorphicForms.GenuineSections.CoverSigns
import Functoriality.SmallRank.LFunctions.Unfolding.ContragredientInvolution
import Functoriality.SmallRank.LFunctions.Unfolding.CosetRepresentatives
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E6
open AdelicSymplecticBasics AdelicThetaCover E4
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
  {f : AdelicMetaplecticGroup C M → ℂ} {ΦR : C.S} {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1}
theorem strictAnti_neg_fin_intCast : StrictAnti fun i : Fin n => -(i : ℤ) := fun _ _ h => neg_lt_neg (by exact_mod_cast h)
theorem mem_leviUnipotentRadical_iff_components {a : AdelicGL F S0 (Fin n)} : a ∈ LeviUnipotentRadical F S0 n ↔ UniT a.1 ∧ UniT a.2 := by
  rw [mem_adelicRadicalGL_iff, isUnitriangular_iff_radical strictAnti_neg_fin_intCast, isUnitriangular_iff_radical strictAnti_neg_fin_intCast]
theorem adelicSiegelLevi_mem_borelRadical {a : AdelicGL F S0 (Fin n)} (h : a ∈ LeviUnipotentRadical F S0 n) : mA a ∈ adelicUnipotentRadicalSp S0 (wtB n) :=
  mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun _ => siegelLevi_mem_unipotentRadical_wtB_iff.2 ((mem_leviUnipotentRadical_iff_components.1 h).1.map _), fun _ => siegelLevi_mem_unipotentRadical_wtB_iff.2 ((mem_leviUnipotentRadical_iff_components.1 h).1.map _),
    siegelLevi_mem_unipotentRadical_wtB_iff.2 (mem_leviUnipotentRadical_iff_components.1 h).2⟩
theorem nA_mem_radA_wtB (b b') : (nA b b' : GA F S0 n) ∈ adelicUnipotentRadicalSp S0 (wtB n) :=
  mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun _ => siegelUnipotent_mem_unipotentRadical_wtB _, fun _ => siegelUnipotent_mem_unipotentRadical_wtB _, siegelUnipotent_mem_unipotentRadical_wtB _⟩
theorem exists_borelRadical_decomposition {x : GA F S0 n} (hx : x ∈ adelicUnipotentRadicalSp S0 (wtB n)) :
    ∃ a ∈ LeviUnipotentRadical F S0 n, ∃ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), x = mA a * u := by
  obtain ⟨h1, h2, h3⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hx
  choose a b ha e using fun w => mem_borelRadical_iff_levi_mul_unipotent.1 (h1 w)
  choose a' b' ha' e' using fun w => mem_borelRadical_iff_levi_mul_unipotent.1 (h2 w)
  obtain ⟨A, B, hA, E⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 h3
  obtain ⟨g, g1, g2⟩ := exists_semilocalGL_of_components a a'
  refine ⟨(g, A), mem_leviUnipotentRadical_iff_components.2 ⟨fun i j hij => ?_, hA⟩, ((fun w => nS (b w), fun v => nS (b' v)), nS B),
    mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun _ => mem_siegelRadical_iff.2 ⟨_, rfl⟩, fun _ => mem_siegelRadical_iff.2 ⟨_, rfl⟩, mem_siegelRadical_iff.2 ⟨_, rfl⟩⟩,
    Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) E⟩
  · refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · have := ha w i j hij
      rw [← g1] at this
      refine this.trans ?_
      simp only [Matrix.one_apply]; split_ifs <;> rfl
    · have := ha' w i j hij
      rw [← g2] at this
      refine this.trans ?_
      simp only [Matrix.one_apply]; split_ifs <;> rfl
  · rw [e, ← g1]; rfl
  · rw [e', ← g2]; rfl
end SymplecticTransfer.E6
