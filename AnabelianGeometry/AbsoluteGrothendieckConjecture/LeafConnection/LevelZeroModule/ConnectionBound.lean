import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.ConnectionEquivariance
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.RestrictionNorm.LeafRestriction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.RadiiAndCharacters
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.PartialDerivative
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoordinateDivision


namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m)

theorem leafRadius_eq_iterate_zero (n : ℕ) : rd p Z.R Z.δ n 0 = pr p n (rd p Z.R Z.δ 0 0) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [rd, pr]
  · simp [rd, pr]; ring
theorem leafRadius_succ (n : ℕ) : pr p 1 (rd p Z.R Z.δ n 0) = rd p Z.R Z.δ (n + 1) 0 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [rd, pr]; ring
  · simp [rd, pr]; ring
theorem m0_gen (n : ℕ) : Gen Z.β (rd p Z.R Z.δ n 0) := leafRadius_eq_iterate_zero Z n ▸ Z.gen n
theorem m0_Lin : Lin Z.G.io Z.β := ⟨Z.G.io_norm, fun i => ⟨((m0_hT Z).2.2 i).1, m0_lin Z i⟩⟩
theorem m0_R_pos : 0 < Z.R := by simpa [rd] using (m0_gen Z 0 0).1

abbrev m0_ν (n : ℕ) : PS m Z.G.CC → ℝ := Z.Q0.nu (rd p Z.R Z.δ n 0)

theorem m0_ν_Φ (n : ℕ) (g : padicIntMvPowerSeries p Z.M.h) : m0_ν Z n (m0_Φ Z g) ≤ 1 := by
  have h := Z.Q0.up _ (m0_gen Z n) _ 1 zero_le_one (hle_leafRestriction_zA_one Z.G.io_norm (m0_lin Z) (fun i => (m0_gen Z n i).1) g)
  rw [m0_Φ_apply]
  exact polyradiusGaussNorm_le_of_forall_le zero_le_one fun t => by rw [finsupp_prod_pow_eq_prod]; exact h.2 t

variable (hNu : CoordinateNormProperties p)
include hNu

theorem isMultiplicativeSpectralNorm_levelZero (n : ℕ) : IsMultiplicativeSpectralNorm Z.β (rd p Z.R Z.δ n 0) (m0_ν Z n) :=
  (hNu _ Z.G.io m _ Z.β Z.Q0 _ (m0_Lin Z) (m0_gen Z n)).2.2.2.2 _ Z.β (fun _ x => ⟨x, rfl⟩) (m0_lin Z)
theorem m0_ν_nn (n : ℕ) {f : PS m Z.G.CC} (hf : f ∈ m0_S Z) : 0 ≤ m0_ν Z n f :=
  ((isMultiplicativeSpectralNorm_levelZero Z hNu n).1 f (hf _ (m0_gen Z n))).1
theorem m0_ν_mul (n : ℕ) {f g : PS m Z.G.CC} (hf : f ∈ m0_S Z) (hg : g ∈ m0_S Z) :
    m0_ν Z n (f * g) = m0_ν Z n f * m0_ν Z n g :=
  (((isMultiplicativeSpectralNorm_levelZero Z hNu n).1 f (hf _ (m0_gen Z n))).2 g (hg _ (m0_gen Z n))).1
theorem m0_ν_sum (n : ℕ) {ι : Type} (s : Finset ι) (F : ι → PS m Z.G.CC) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ j ∈ s, F j ∈ m0_S Z ∧ m0_ν Z n (F j) ≤ K) : m0_ν Z n (∑ j ∈ s, F j) ≤ K :=
  (Finset.sum_induction F (fun f => f ∈ m0_S Z ∧ m0_ν Z n f ≤ K)
    (fun f g hf hg => ⟨add_mem hf.1 hg.1,
      (((isMultiplicativeSpectralNorm_levelZero Z hNu n).1 f (hf.1 _ (m0_gen Z n))).2 g (hg.1 _ (m0_gen Z n))).2.trans (max_le hf.2 hg.2)⟩)
    ⟨zero_mem _, (isMultiplicativeSpectralNorm_levelZero Z hNu n).2.1 0 K hK ⟨∅, fun _ => 0, by simp, by simp, by simp⟩⟩ hF).2

theorem m0_ν_s (n : ℕ) : (p : ℝ) ^ n * Z.R ≤ m0_ν Z n (MvPowerSeries.X 0) := by
  have hX := (gaussLe_X (CC := Z.G.CC) (m0_Gen_nn (m0_gen Z n)) 0).1
  rw [m0_ν, (hNu _ Z.G.io m _ Z.β Z.Q0 _ (m0_Lin Z) (m0_gen Z n)).1 _ hX]
  have := norm_coeff_mul_le_polyradiusGaussNorm hX (Finsupp.single 0 1)
  rw [finsupp_prod_pow_eq_prod, prod_pow_finsupp_single] at this
  simpa [rd] using this

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
