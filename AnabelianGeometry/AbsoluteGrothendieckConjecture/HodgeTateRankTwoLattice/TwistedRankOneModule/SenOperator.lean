import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.ChainRule
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Leibniz.DerivationBound
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.CyclotomicRadii
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Derivative

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.Kx

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two AbsoluteGrothendieck.SenOperatorRankOne.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def algebraicElementStabilizer (a : PadicAlgCl p) : Subgroup (padicInertiaSubgroup p) :=
  (IntermediateField.adjoin ℚ_[p] ({a} : Set (PadicAlgCl p))).fixingSubgroup.comap
    (padicInertiaSubgroup p).subtype

theorem algebraicElementStabilizer_open (a : PadicAlgCl p) : IsOpen (algebraicElementStabilizer a : Set (padicInertiaSubgroup p)) := by
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({a} : Set (PadicAlgCl p))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  rw [algebraicElementStabilizer, Subgroup.coe_comap]
  exact (IntermediateField.fixingSubgroup_isOpen _).preimage continuous_subtype_val

theorem algebraicElementStabilizer_smul (a : PadicAlgCl p) (σ : padicInertiaSubgroup p) (hσ : σ ∈ algebraicElementStabilizer a) :
    σ • (a : ℂ_[p]) = a := by
  have h1 := Subgroup.mem_comap.1 hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at h1
  have h2 := h1 a (IntermediateField.subset_adjoin _ _ (Set.mem_singleton a))
  show (σ : padicAbsGaloisGroup p) • (a : ℂ_[p]) = a
  rw [padicAbsGalois_smul_coe]
  exact congrArg _ h2

end

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.Kx
