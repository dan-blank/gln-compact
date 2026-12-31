import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Components

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

theorem HLe_sum (hr : ∀ i, 0 ≤ r i) {ι : Type} (s : Finset ι) (F : ι → PS m CC) {K : ℝ}
    (hF : ∀ x ∈ s, HLe β r (F x) K) : HLe β r (∑ x ∈ s, F x) K :=
  Finset.sum_induction F (fun f => HLe β r f K) (fun _ _ h1 h2 => by simpa using HLe_add hr h1 h2)
    HLe_zero hF

end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
