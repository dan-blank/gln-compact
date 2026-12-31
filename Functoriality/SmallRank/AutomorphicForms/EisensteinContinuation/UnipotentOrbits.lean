import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.OrbitIntegralVanishing
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.UnipotentCocompactness
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticHypotheses
import Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.HeightIntegrability
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.L
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover AbstractUnfolding EisensteinContinuation.C
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n j : ℕ}
abbrev MaximalParabolicRadical (S0 : Finset (Pl F)) (n j : ℕ) := adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n j)
def Stab (S0 : Finset (Pl F)) (j : ℕ) (g : Sp n F) : Subgroup (MaximalParabolicRadical S0 n j) :=
  (((GlobalIntertwining.RationalSiegelParabolic n F).comap (MulAut.conj g).toMonoidHom).map (ιGH S0)).subgroupOf _
theorem Stab_le (g : Sp n F) : Stab S0 j g ≤ (ΓG S0 n).subgroupOf _ := fun _ ⟨η, _, e⟩ => mem_ΓG.2 ⟨η, e⟩
instance (g : Sp n F) : Countable (Stab S0 j g) := (Subgroup.inclusion_injective (Stab_le g)).countable
instance (g : Sp n F) : DiscreteTopology (Stab S0 j g) :=
  DiscreteTopology.of_continuous_injective (f := Subgroup.inclusion (Stab_le g))
    (continuous_subtype_val.subtype_mk _) (Subgroup.inclusion_injective _)
theorem swap_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] [T2Space X] [T2Space Y]
    {α : Measure X} {β : Measure Y} [SFinite α] [SFinite β] [IsFiniteMeasureOnCompacts α]
    [IsFiniteMeasureOnCompacts β] {A K : Set X} {B K' : Set Y} [IsProbabilityMeasure (α.restrict A)]
    {g : X → Y → ℂ} (hg : Continuous (Function.uncurry g)) (h1 : IsCompact K) (h2 : A ⊆ K) (h3 : IsCompact K')
    (h4 : B ⊆ K') {I : ℂ} (s1 : ∀ x, ∫ y in B, g x y ∂β = I) (s2 : ∀ y, ∫ x in A, g x y ∂α = 0) : I = 0 := by
  have hI : Integrable (Function.uncurry g) ((α.restrict A).prod (β.restrict B)) := by
    rw [Measure.prod_restrict]
    exact (hg.continuousOn.integrableOn_compact (h1.prod h3)).mono_set (Set.prod_mono h2 h4)
  have := integral_integral_swap hI
  simpa only [s1, s2, integral_const, smul_zero, probReal_univ, one_smul] using this
end EisensteinContinuation.L
end
end
