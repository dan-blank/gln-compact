import GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.DegreeFormula
import GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.BandFormula
import GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.LatticeMeasure
import GaussianModel.FormsAsCovers.SheafTests.CuspForms.SublatticeValues
import GaussianModel.FormsAsCovers.ShtukaGraph.Main

noncomputable section
namespace FormsAsCovers.Near.Cross
open Filter Topology Tests Tests.Space Tests.Global Grand Grand.Limit NumberField IsDedekindDomain RamanujanBound.Statement
open FormsAsCovers.Graph (graph band step PairPlaces pair pole leg IsDivisor deg cl)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open MvPolynomial (X)
variable {n N j : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {P : Type} [PairPlaces n P] {S : Set P}
  {v : HeightOneSpectrum (𝓞 (Fld n))} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {α : Fin (frank n) → ℂ} {ψ ψ' ρ ρ' : ℝ → ℝ} {σ : ℝ}
  (K : Charts S (fun p => (pair p).chain) (fun p => graph (pair p).det) N)

variable (N φ) in
def square (ρ : ℝ → ℝ) (z : Lattices n N) : ℝ := ρ (spot z) * Complex.normSq (Cusp.value N φ z)

theorem lipschitz_turn (l : LocallyLipschitz ρ) (c : ℂ) : LocallyLipschitz fun t => c * ρ t :=
  (lipschitzWith_smul c).locallyLipschitz.comp (Complex.isometry_ofReal.lipschitzWith.locallyLipschitz.comp l)

theorem isWeight_turn (tame : IsTame N φ) (l : LocallyLipschitz ρ) (k : HasCompactSupport ρ) (c : ℂ) : Cusp.IsWeight (weight N φ fun t => c * ρ t) :=
  tame.isWeight (lipschitz_turn l c) (k.comp_left (g := fun r : ℝ => c * r) (by simp))

variable [FormsAsCovers.Graph.IsGauss (Fld n)]

end FormsAsCovers.Near.Cross
