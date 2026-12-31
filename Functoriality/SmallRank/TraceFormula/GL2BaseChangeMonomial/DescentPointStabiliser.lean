import Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.Statement
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.FreeActionOrbitIntegrals
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.ShellPointAlgebra
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RegularOrbitalIntegrals (matrixPart_mk rw_mk cl_mk mk_eta x_ext act_one act_act d1_act d2_act D1_act D2_act D1_borderedPoint₂ D2_borderedPoint₂ d1_borderedPoint d2_borderedPoint mt_yd_eq_Bk row_borderedPoint column_borderedPoint
  act_embed_borderedPoint stab eq_of_yd_eq reg_iff regular_borderedPoint_iff reg_act AppendLast v_ext emb_eq det_ne)
variable {K : Type} [Field K] [NumberField K] {j n : ℕ} {v : Pl K}

open ShellPointAlgebra
instance hasCompactOpenSubgroupBasis_local : SimpleTraceFormula.LG (GLv (Fin n) v) := SimpleTraceFormula.gl_borel
instance hKh : (hK v n).IsHaarMeasure := SymplecticTransfer.haarGL_haar
end CyclicBaseChange.E.ShellPointAlgebra
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DescendedLocalForm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open FreeActionSection RegularOrbitalIntegrals
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
def cO (b : LocalCoordinateSpace v n) : ℂ := if ‖b‖ ≤ 1 then 1 else 0
structure StabiliserCharacterData (A : Type) [TopologicalSpace A] (v : Pl K) (n : ℕ) where
  β : A → LocalCoordinateSpace v n
  s : A → LocalCoordinateSpace v n → A
  χ : LocalCoordinateSpace v n → ℂ
  cβ : Continuous β
  cs : Continuous fun p : A × LocalCoordinateSpace v n => s p.1 p.2
  e1 : ∀ a b, β (s a b) = b
  e2 : ∀ a b b', s (s a b) b' = s a b'
  e3 : ∀ a, s a (β a) = a
  lc : IsLocallyConstant χ
  ad : ∀ a b, χ (a + b) = χ a * χ b
variable {A : Type} [TopologicalSpace A] [T2Space A] (c : StabiliserCharacterData A v n)
def StabiliserCharacterData.R (f : A → ℂ) (a : A) : ℂ := cO (c.β a) * c.χ (-c.β a) * ∫ b, c.χ b * f (c.s a b) ∂SymplecticTransfer.integralVectorHaar n v
end CyclicBaseChange.E.DescendedLocalForm
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DescentStabiliserContinuity
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open FreeActionSection RegularOrbitalIntegrals DescendedLocalForm
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
instance scG (n : ℕ) : SecondCountableTopology (GLv (Fin n) v) := (ShellPointAlgebra.hasCompactOpenSubgroupBasis_local (n := n) (v := v)).toSecondCountableTopology
instance lcG (n : ℕ) : LocallyCompactSpace (GLv (Fin n) v) := (ShellPointAlgebra.hasCompactOpenSubgroupBasis_local (n := n) (v := v)).toLocallyCompactSpace
set_option synthInstance.maxHeartbeats 400000 in
instance omG (m n : ℕ) : OpensMeasurableSpace (GLv (Fin m) v × GLv (Fin n) v) := Prod.opensMeasurableSpace
set_option synthInstance.maxHeartbeats 400000 in
instance sfK (n : ℕ) : SFinite (hK v n) := by
  haveI : SigmaCompactSpace (GLv (Fin n) v) := inferInstance
  haveI : SigmaFinite (hK v n) := Measure.IsHaarMeasure.sigmaFinite _
  infer_instance
end CyclicBaseChange.E.DescentStabiliserContinuity
end
end
