import Functoriality.SmallRank.Adeles.AdelicGroups.ProductHaarMeasure
import Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Functoriality.SmallRank.PadicGroups.Exponents.RootSums
import Functoriality.SmallRank.PadicGroups.MetaplecticCover.ModulusCharacter
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.CompactIntegration
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem isMod_any {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {V : Subgroup G} [LocallyCompactSpace V] {t : G} {c : ℝ≥0}
    (h : IsMod V t c) (ν : Measure V) [ν.IsHaarMeasure] {s : Set G} (hs : MeasurableSet s) :
    ν {x | t⁻¹ * x.1 * t ∈ s} = c * ν {x | x.1 ∈ s} := by
  obtain ⟨μ, hμ, h⟩ := h
  obtain ⟨a, -, rfl⟩ := haar_eq_smul ν μ
  simp only [Measure.smul_apply, h s hs, ENNReal.smul_def, smul_eq_mul]; ring
end WhittakerFunctionals
