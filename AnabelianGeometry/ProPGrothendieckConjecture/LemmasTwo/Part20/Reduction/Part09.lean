import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.IR ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] {k : ℕ} (G : CuspidalGraphOfGroups Q k 0) (α : E →* MulAut Q) (P : Set (E × padicAbsGaloisGroup p)) {F : ClosedCurveField p} (W : CurveWithCusps F) (h : F.Au → Q)
variable {O : Subgroup Q} (l : O →* Multiplicative ℤ_[p]) (m : ℕ)
def AllTailsMovedAsDeckMaps (e : E) (S : Set ℤ_[p]) : Prop := ∃ (r c : ℕ) (g : _) (q : O) (χ : F.Au → ZMod (p ^ m * p)) (v : Fin r → SheetVertexData F), W.RankCuspCondition r c ∧ ActsUpToConjugation α P W h g e q ∧ F.res g ∈ padicInertiaSubgroup p ∧ (∃ o ∈ W.J, χ o = 1) ∧ (∃ t, Transcendental (Qb p) t ∧ W.J ≤ F.PointwiseFixingSubgroup {t} ∧ g t = t) ∧
  (∀ s ∈ W.J, ∀ (y : O) (a : ℤ), y = h s → (χ s = a ↔ (p : ℤ_[p]) ^ (m + 1) ∣ (l y).toAdd - a)) ∧ ∀ i, IsArtinSchreierVertex W (v i) χ ∧ (∀ j, ∀ s ∈ W.J, ∀ V ∈ (v i).P, s • V ∈ (v j).P → i = j) ∧
    ∃ u ∈ W.J, (v i).ShiftsReductionBy (u⁻¹ * g) 0 ∧ ∀ y : O, y = h u → (l (q⁻¹ * y)).toAdd ∈ S
def Tm (D : Subgroup Q) (b : ℕ) : Prop := ∃ (s : E) (S S' : Set ℤ_[p]), (∃ c ∈ HomologyTrivialStabilizer₂ p {⇑(α s)} O, ∀ y, (c y).1 = α s y) ∧ (∀ x ∈ S, ∀ x' ∈ S', ¬ (p : ℤ_[p]) ^ (m + 1) ∣ b * (x - x')) ∧
  ∀ A T, A = D ∧ T = S ∨ A ∈ OtherVertexGroups G O D ∧ T = S' → ∃ (F : ClosedCurveField p) (W : CurveWithCusps F) (h : _), IsProPGroupOfCurve G α P W h A ∧ AllTailsMovedAsDeckMaps α P W h l m s T
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
