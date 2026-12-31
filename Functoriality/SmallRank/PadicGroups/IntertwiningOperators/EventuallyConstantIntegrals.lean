import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.LaurentPolynomials
import Functoriality.SmallRank.PadicGroups.LocalSections.FlatSections
import Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
open MeasureTheory Filter Topology
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G4
section ev
variable {S : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {μ : Measure S} [μ.IsHaarMeasure] {h h' : S → Y} {w w' : Y}
theorem lc_int {X : Type} {g : S → X} (l : IsLocallyConstant g) (φ : X → ℂ) {T : Set S}
    (hT : IsCompact T) : IntegrableOn (fun u => φ (g u)) T μ :=
  (l.comp φ).continuous.continuousOn.integrableOn_compact hT
theorem lc_sum {X : Type} {g : S → X} (l : IsLocallyConstant g) {T : Set S} (hT : IsCompact T) :
    ∃ (R : Finset X) (c : X → ℂ), (∀ x ∈ R, ∃ u, g u = x) ∧
      ∀ φ : X → ℂ, ∫ u in T, φ (g u) ∂μ = ∑ x ∈ R, c x * φ x := by
  classical
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT
  have hf := (l.comp_continuous (continuous_subtype_val (p := (· ∈ T)))).range_finite
  refine ⟨hf.toFinset, fun x => ∫ u in T, (if g u = x then 1 else 0) ∂μ, fun x hx => ?_, fun φ => ?_⟩
  · obtain ⟨u, hu⟩ := hf.mem_toFinset.1 hx; exact ⟨u.1, hu⟩
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ fun x _ => lc_int l (fun y => (if y = x then 1 else 0) * φ x) hT]
  refine setIntegral_congr_fun hT.measurableSet fun u hu => ?_
  have : g u ∈ hf.toFinset := hf.mem_toFinset.2 ⟨⟨u, hu⟩, rfl⟩
  simp [this]
variable {σ : Type} [Fintype σ] {q : ℝ}
end ev
end SymplecticTransfer.G4
