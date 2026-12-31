import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.IR (SurfacePowerSeriesRing)
open scoped MvPowerSeries.WithPiTopology
section
variable {K : Type} [Field K] (R : ValuationSubring K) {r : ℕ} (Ω : Matrix (Fin r) (Fin r) K)
def IsIntegralMatrix₁₃ {m n : Type} (b : Matrix m n K) : Prop := ∀ i j, b i j ∈ R
def MatrixEntryCondition {m n : Type} (b : Matrix m n K) : Prop := ∀ i j, R.valuation (b i j) < 1
def IsUnimodularAlternatingForm : Prop := 2 ≤ r ∧ IsIntegralMatrix₁₃ R Ω ∧ Ωᵀ = -Ω ∧ R.valuation Ω.det = 1 ∧ ∀ n : ℕ, n ≠ 0 → R.valuation (n : K) = 1
def SquareMatrixCondition (b : Matrix (Fin r) (Fin r) K) : Prop := ∃ s : K, b = s • 1
abbrev sp (N : Subgroup (GL (Fin r) K)) : Submodule K (Matrix (Fin r) (Fin r) K) := .span K ((↑) '' (N : Set (GL (Fin r) K)))
end
section
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
def IsPointOfLevel₂ (n : ℕ) (ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p]) : Prop := Continuous ev ∧ ∀ i, (1 + ev (X i)) ^ p ^ n = 1
end
section
variable (p : ℕ) [Fact p.Prime] (h : ℕ)
abbrev LayerCoefficientField : Type := FractionRing (SurfacePowerSeriesRing p h)
abbrev ge : SurfacePowerSeriesRing p h →+* LayerCoefficientField p h := algebraMap _ _
structure OrderValuationLatticeBasis where
  R : ValuationSubring (LayerCoefficientField p h)
  s : Matrix (Fin h ⊕ Fin h) (Fin (2 * h - 2)) (LayerCoefficientField p h)
  π : Matrix (Fin (2 * h - 2)) (Fin h ⊕ Fin h) (LayerCoefficientField p h)
  Ω : Matrix (Fin (2 * h - 2)) (Fin (2 * h - 2)) (LayerCoefficientField p h)
  val : ∀ a b, b ≠ 0 → (ge p h a / ge p h b ∈ R ↔ b.order ≤ a.order)
  int : IsIntegralMatrix₁₃ R s ∧ IsIntegralMatrix₁₃ R π ∧ IsUnimodularAlternatingForm R Ω
  bas : π * s = 1 ∧ π *ᵥ (ge p h ∘ X) = 0 ∧ ∀ w, mu (ge p h ∘ X) w = 0 ↔ ∃ t : LayerCoefficientField p h, w = s *ᵥ (π *ᵥ w) + t • (ge p h ∘ X)
  frm : ∀ v w, v ⬝ᵥ Ω *ᵥ w = mu (s *ᵥ v) (s *ᵥ w)
variable {p h} {k : ℕ} (P : MultilinearMap (LayerCoefficientField p h) (fun _ : Fin k => Fin h ⊕ Fin h → LayerCoefficientField p h) (LayerCoefficientField p h)) (γ : RingAut (SurfacePowerSeriesRing p h)) (J J' : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (SurfacePowerSeriesRing p h)) (ν : ℂ_[p] →* ℝ)
end
def ForAllPrimesAndNaturals (T : ∀ (p : ℕ) [Fact p.Prime], ℕ → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] h, p ≠ 2 → 2 ≤ h → T p h
def FourthLayerStatement : Prop := ForAllPrimesAndNaturals fun p _ h => Nonempty (OrderValuationLatticeBasis p h)
end ProPGrothendieck.PowerSeriesLayers
