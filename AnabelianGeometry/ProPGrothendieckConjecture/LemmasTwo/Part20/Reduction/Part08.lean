import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.ProPKernelStatements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.IR ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] {k : ℕ} (G : CuspidalGraphOfGroups Q k 0) (α : E →* MulAut Q) (P : Set (E × padicAbsGaloisGroup p)) {F : ClosedCurveField p} (W : CurveWithCusps F) (h : F.Au → Q)
def ActsUpToConjugation (g : F.Au) (e : E) (q : Q) : Prop := W.NormalisesGroupAndCusps g ∧ (e, F.res g) ∈ P ∧ ∀ s ∈ W.J, h (g * s * g⁻¹) = q * α e (h s) * q⁻¹
def IsProPGroupOfCurve (A : Subgroup Q) : Prop := W.IsHyperbolic₂ ∧ (∀ s ∈ W.J, (h s = 1 ↔ s ∈ K.ProPQuotientKernel₂ W) ∧ ∀ t ∈ W.J, h (s * t) = h s * h t) ∧ h '' W.J = A ∧ (∀ U : OpenSubgroup Q, ∃ H, W.IsCoveringGroup H ∧ ∀ s, s ∈ H ↔ s ∈ W.J ∧ h s ∈ U) ∧
  (∀ y ∈ A, (∃ i g, g * y * g⁻¹ ∈ Cyc (G.c i)) ↔ ∃ V ∈ W.C, ∃ s ∈ W.J, s • V = V ∧ h s = y) ∧ ∀ U ∈ 𝓝 (1 : E), HyperbolicCurves.HoldsNearIdentity₃ F fun g => ∃ e ∈ U, ActsUpToConjugation α P W h g e 1
variable {O : Subgroup Q} (l : O →* Multiplicative ℤ_[p]) (m : ℕ)
end
def ForallTailData (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] (k : ℕ), CuspidalGraphOfGroups Y.Q k 0 → (E →* MulAut Y.Q) → Set (E × padicAbsGaloisGroup p) → Prop → Prop) : Prop := SO.FiniteOrbits₃.ForallSurfaceGroupGraphs fun p _ Y k G =>
  ∀ (K Ω E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group E] [TopologicalSpace E] [Pf E] (X : Mx (cy p K Ω) Y.g 0 Y.Q E) ι (α : E →* MulAut Y.Q), X.S.a = Y.a → X.S.b = Y.b →
    (∀ e q, X.j (α e q) = e * X.j q * e⁻¹) → (∀ v, IsLocalCurveAction X ι (MarkedSurfaceGroups.VertexEdgeMarkGroups G v) Subtype.val) → T p Y E k G α (PairsOverPlace X.π.toMonoidHom ι) (LocalExtensionCondition X)
def CurvesOfLayer : Prop := ForallTailData fun p _ Y _ _ _ _ G α P _ => ∀ O : OpenSubgroup Y.Q, ∀ A ∈ LayerVertexGroups G O.toSubgroup, ∃ (F : ClosedCurveField p) (W : CurveWithCusps F) (h : _), IsProPGroupOfCurve G α P W h A
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
