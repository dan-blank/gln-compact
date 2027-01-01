import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.ChowFormSplitting
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.DiagonalCoordinateChange

namespace AbsoluteGrothendieck.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem supp_C_mul_iff₂ {n : ℕ} (c : ℂ_[p]) (hc : c ≠ 0) (P : BigradedPolynomial p n) {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω]
    (y : Fin n → Ω) : Supp p (MvPolynomial.C c * P) y ↔ Supp p P y := by
  have hc' : algebraMap ℂ_[p] Ω c ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap ℂ_[p] Ω).injective]; exact hc
  refine forall₂_congr fun t w => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [map_mul, MvPolynomial.aeval_C, mul_eq_zero, or_iff_right hc']

theorem chF_C_mul {n : ℕ} (c : ℂ_[p]) (hc : c ≠ 0) (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] (δ : ℕ)
    (P : BigradedPolynomial p n) (h : SplitsOnHyperplanes p Ω δ P) : SplitsOnHyperplanes p Ω δ (MvPolynomial.C c * P) := by
  refine ⟨mul_ne_zero (by simpa using hc) h.1, fun d hd => h.2.1 ?_, ?_, ?_⟩
  · rw [MvPolynomial.coeff_C_mul] at hd
    exact right_ne_zero_of_mul hd
  · obtain ⟨c0, hc0, hsw⟩ := h.2.2.1
    refine ⟨c0, hc0, ?_⟩
    rw [map_mul, hsw, MvPolynomial.rename_C]
    ring
  · intro t ht
    have e : polynomialInSecondVariables p (MvPolynomial.C c * P) t = MvPolynomial.C (algebraMap ℂ_[p] Ω c) * polynomialInSecondVariables p P t := by
      simp [polynomialInSecondVariables, MvPolynomial.algebraMap_apply]
    rw [e] at ht ⊢
    obtain ⟨c', y, heq, hy⟩ := h.2.2.2 t (right_ne_zero_of_mul ht)
    refine ⟨algebraMap ℂ_[p] Ω c * c', y, ?_, fun i => ⟨(hy i).1, (supp_C_mul_iff₂ c hc P _).2 (hy i).2⟩⟩
    rw [heq, linProd, linProd, map_mul, mul_assoc]

end
end AbsoluteGrothendieck.LevelTower.Yy
