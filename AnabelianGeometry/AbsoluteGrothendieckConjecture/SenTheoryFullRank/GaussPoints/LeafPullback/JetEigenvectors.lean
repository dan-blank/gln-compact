import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.TorsionPoint

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback

open AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Lam

variable {h g R : ℕ} {K : Type*} [Field K]

def openImageJetTransferMap (io : ℂ_[p] →+* K) (ψ : Fin h → MvPowerSeries (Fin g) K) (k : ℕ) :
    (Fin R × multiIndexDegLe h k → ℂ_[p]) →+ (Fin R × multiIndexDegLe g k → K) where
  toFun y jK := ∑ I ∈ multiIndicesDegreeLe h (multiIndexTotalDegree jK.2.1),
    io (extendByZeroMultiIndex y jK.1 I) * coeff jK.2.1 (∏ i, ψ i ^ (I i))
  map_zero' := by
    funext jK
    simp [extendByZeroMultiIndex]
  map_add' y y' := by
    funext jK
    simp only [Pi.add_apply, extendByZeroMultiIndex_add, map_add, add_mul, Finset.sum_add_distrib]

theorem openImageJetTransferMap_apply (io : ℂ_[p] →+* K) (ψ : Fin h → MvPowerSeries (Fin g) K) (k : ℕ)
    (y : Fin R × multiIndexDegLe h k → ℂ_[p]) (jK : Fin R × multiIndexDegLe g k) :
    openImageJetTransferMap io ψ k y jK = ∑ I ∈ multiIndicesDegreeLe h (multiIndexTotalDegree jK.2.1),
      io (extendByZeroMultiIndex y jK.1 I) * coeff jK.2.1 (∏ i, ψ i ^ (I i)) := rfl

theorem openImageJetTransferMap_smul (io : ℂ_[p] →+* K) (ψ : Fin h → MvPowerSeries (Fin g) K) (k : ℕ) (a : ℂ_[p])
    (y : Fin R × multiIndexDegLe h k → ℂ_[p]) : openImageJetTransferMap io ψ k (a • y) = io a • openImageJetTransferMap io ψ k y := by
  funext jK
  simp only [openImageJetTransferMap_apply, Pi.smul_apply, smul_eq_mul, extendByZeroMultiIndex_smul, map_mul, Finset.mul_sum,
    mul_assoc]

end Lam

variable {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem taylorCoeffAt_C_zero₂ {h : ℕ} (z : Fin h → ℂ_[p]) (a : ℂ_[p]) : taylorCoeffAt z (C a) 0 = a := by
  rw [← monomial_zero_eq_C_apply, taylorCoeffAt_monomial]
  simp

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
