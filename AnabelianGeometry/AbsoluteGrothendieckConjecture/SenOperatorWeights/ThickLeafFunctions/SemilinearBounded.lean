import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Monomials
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.TwistNorm

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC]

theorem NLe_sum (hr : ∀ i, 0 ≤ r i) {ι : Type} (s : Finset ι) (F : ι → LeafSeriesFractionField m CC) {K : ℝ}
    (hF : ∀ x ∈ s, NLe β r (F x) K) : NLe β r (∑ x ∈ s, F x) K :=
  Finset.sum_induction F (fun f => NLe β r f K) (fun _ _ h1 h2 => by simpa using NLe_add hr h1 h2)
    NLe_zero hF

variable {R f : ℕ} {L : LeafModule₂ p CC m h R f}

end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
