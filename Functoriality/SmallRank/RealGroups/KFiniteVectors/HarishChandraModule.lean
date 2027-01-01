import Functoriality.SmallRank.AutomorphicForms.ArchimedeanComponent.CoefficientMaps
import ForMathlib.Compatibility.ShortNames
import Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace ContDiff Classical
noncomputable section
namespace KFiniteVectors.HarishChandraIrreducibility
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath ContinuousLinearMap
open AutomorphicRepresentationsGL.Loc (mem_adelicMaximalCompact isCompact_adelicMaximalCompact₄ Kf mem_Kf cp isCompact_unitaryMaximalCompact Kf_compact expG_add expG_zero continuous_expG lD)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (D : Dat π)
def CuspFiniteVectorSpan (π : Cusp K (Fin n)) : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) := Submodule.span ℂ π.fin
theorem mem_FS {f} : f ∈ CuspFiniteVectorSpan π ↔ f ∈ π.fin := by
  obtain ⟨D⟩ := dat π
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  obtain ⟨φ, a, rfl⟩ := (Submodule.span_le (p := ((KFiniteSubmodule (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n)).comap D.i).map π.1.subtype)).2
    (fun f hf => ⟨⟨f, hf.1⟩, (D.fin_iff _).1 hf, rfl⟩) h
  exact (D.fin_iff _).2 a
theorem FS_le : CuspFiniteVectorSpan π ≤ π.1 := fun _ h => (mem_FS.1 h).1
def I : CuspFiniteVectorSpan π →ₗ[ℂ] D.E.E := D.i ∘ₗ Submodule.inclusion FS_le
variable {D} {w : AutomorphicRepresentationsGL.RP K} {A : URep (GL (Fin n) ℝ)} {ι : A.E →L[ℂ] D.E.E}
variable (w)
variable (D)
end KFiniteVectors.HarishChandraIrreducibility
