import Functoriality.SmallRank.AutomorphicForms.GenuineSections.FinitenessAndBounds
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.PureTensors
import Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.FinitenessAndLevel
import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.WeilRepresentation
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LocalBounds
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E4
open AdelicSymplecticBasics GlobalWeilRepresentation AdelicThetaCover
theorem continuous_of_continuous_mul_compact {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y]
    {P K : Set G} (hP : IsClosed P) (hK : IsCompact K) (hs : ∀ g, ∃ k ∈ K, g * k⁻¹ ∈ P) {f : G → Y}
    (h : Continuous fun q : P × K => f (q.1.1 * q.2.1)) : Continuous f := by
  have := isCompact_iff_compactSpace.1 hK
  let S : Set (G × K) := {q | q.1 * q.2.1⁻¹ ∈ P}
  have hS : IsClosed S := hP.preimage (by fun_prop)
  have q : IsQuotientMap fun q : S => q.1.1 :=
    (isClosedMap_fst_of_compactSpace.comp hS.isClosedMap_subtype_val).isQuotientMap (by fun_prop)
      fun g => let ⟨k, a, b⟩ := hs g; ⟨⟨(g, ⟨k, a⟩), b⟩, rfl⟩
  rw [q.continuous_iff]
  refine (h.comp (f := fun q : S => (⟨q.1.1 * q.1.2.1⁻¹, q.2⟩, q.1.2)) (by fun_prop)).congr fun q => ?_
  simp
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
  {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
variable {𝒰 : PMs S0 n} {fv : LocalSectionTuple ψ M}
end SymplecticTransfer.E4
end
end
