import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowersStatements
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Descent
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.FiniteIndex
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.OpenSubgroupCriterionFirstCase
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem exists_isOpen_frattini {p g : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {a b : Fin g → Q} (hs : IsProPSurfaceGroup p a b) : ∃ U : Subgroup Q, IsOpen (U : Set Q) ∧ LiesInFrattiniSubgroup p U := by
  have : Finite {f : Q →* Multiplicative (ZMod p) // Continuous f} := .of_injective (fun f => (f.1 ∘ a, f.1 ∘ b)) fun f f' e => Subtype.ext
    ((hs.2.2 (Multiplicative (ZMod p)) (.of_card (n := 1) (by simp)) _ _ (surface_relation_eq_one_of_comm _ _)).unique ⟨(IsLocallyConstant.iff_continuous _).2 f.2, congrArg Prod.fst e, congrArg Prod.snd e⟩
      ⟨(IsLocallyConstant.iff_continuous _).2 f'.2, rfl, rfl⟩)
  refine ⟨⨅ f : {f : Q →* Multiplicative (ZMod p) // Continuous f}, f.1.ker, ?_, fun f c => iInf_le_of_le ⟨f, c⟩ le_rfl⟩
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun f => (isOpen_discrete {1}).preimage f.2
end ProPGrothendieck.IR
