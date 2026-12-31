import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.OpenSubgroupForms

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sec
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sc_span {h : ℕ} {cb : Fin h → Fin h → ℂ_[p]} (hli : LinearIndependent ℂ_[p] cb) (c : Fin h → ℂ_[p]) :
    ∃ μ : Fin h → ℂ_[p], ∑ k, μ k • cb k = c := by
  have hs : Submodule.span ℂ_[p] (Set.range cb) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hc : c ∈ Submodule.span ℂ_[p] (Set.range cb) := hs ▸ Submodule.mem_top
  exact (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 hc

theorem sc_smul_sum {h : ℕ} (σ : padicAbsGaloisGroup p) (f : Fin h → ℂ_[p]) : σ • ∑ k, f k = ∑ k, σ • f k :=
  map_sum (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) f Finset.univ

theorem sc_smul_mul (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a * b) = σ • a * σ • b :=
  map_mul (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) a b

theorem sc_smul_sub (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a - b) = σ • a - σ • b :=
  map_sub (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) a b

theorem sc_inv_smul (σ : padicAbsGaloisGroup p) (a : ℂ_[p]) : σ⁻¹ • σ • a = a := inv_smul_smul σ a

theorem sc_smul_zero (σ : padicAbsGaloisGroup p) : σ • (0 : ℂ_[p]) = 0 :=
  map_zero (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ)

end
end AbsoluteGrothendieck.OpenSubgroupModule.Sec
