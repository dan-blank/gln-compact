import ArtinConjecture.SolubleLayers.Main.Layers.Statement
import Functoriality.AdmissibleClasses.Statements.AlternatingA5
import Functoriality.Statements.Statements.CompletedLFunctions.AdjointLift
import Functoriality.ClassesOfFields.ExactTransferClass
import Functoriality.ClassesOfFields.TransfersToModels
import Functoriality.Statements.AutomorphicForms.AdjointLift.Equidistribution
import ArtinConjecture.SolubleLayers.Main.Layers.AbsoluteGaloisGroup
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinSoluble.H
open AdmissibleClasses.P.Y Main.Wide
open CharactersWithLocalConditions (Fld Gal)

theorem Cls.forms {𝒞} (c : Cls 𝒞) (K : Type) [Field K] [NumberField K] (a : AdM 𝒞 K) : AdmissibleField.RamanujanSelbergLeSixOrEssSelfDualSeven K ∧ TransferCuspidality.TransfersOverField K := by
  let := cl 𝒞
  have := number_field_class_frame_of_criterion_frame c.cuspidalityCriterionFrame_holds
  have H := Cls.exactTransferInputs_holds
  have ram := AdmissibleClasses.P.ExactLifts₂.LowRankTransfers.endRam H c.class_conditions_hold (fun k _ K _ _ σ a => a k σ) K a
  have e2 := H.automorphicTransferInputs_holds.e2 H.automorphicTransferInputs_holds.dn H.automorphicTransferInputs_holds.up H.automorphicTransferInputs_holds.isobaricSumRealization₂ H.automorphicTransferInputs_holds.rkl H.automorphicTransferInputs_holds.rks K
  obtain ⟨k, _, ⟨s⟩⟩ := AutomorphicRepComparison.models.1 K
  have t := H.automorphicTransferInputs_holds.transportAlongFieldIso₂ H.automorphicTransferInputs_holds.tr k K s
  refine ⟨ram, fun f f' h => ?_, ?_, fun f n u => u.mono fun v ⟨x, h⟩ => ⟨x, h, (ram f (.inl n)).2.2.2.1 v x h⟩⟩
  · obtain ⟨S, h1, h2, h3⟩ := e2.1 (t.1 (AdmissibleClasses.P.ExactLifts₂.LowRankTransfers.r2_fld H (second_assembled_auxiliary_statement H c.cuspidalityCriterionFrame_holds) AdmissibleClasses.P.SO.M.infta (a k s) (c.cuspidalityCriterionFrame_holds.tensorSpherical k (a k s)))) f f'
    exact ⟨S, h1, (h3 (.inl h)).1, h2, (h3 (.inl h)).2⟩
  · refine e2.2.2.1 (t.2.2.2 (AdmissibleClasses.P.SO.SolubleCaseSeventhAuxiliary.r4_fld H.I H.automorphicTransferInputs_holds H.plD H.c4 AdmissibleClasses.P.SO.M.infta (a k s) (AdmissibleClasses.P.NumberFieldClassFrame.tpw k (a k s)) fun f u v sp => ?_))
    exact tempered_at_spherical_ofUnitaryCusp H (c.class_conditions_hold.c67 k (a k s) ⟨⟨2, f⟩, two_pos, u⟩ (.inl (by show 2 ≤ 6; omega))) (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 sp)

theorem mix {k K : Fld} [NumberField k] [NumberField K] (le : k ≤ K)
    (h : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ [Algebra k K], AutomorphicRepresentation.Transfers k K r) : AdmissibleClasses.Q.Tr k K := by
  obtain ⟨a, ε, r, L⟩ : ∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r := (LocalCorrespondence.llc_of_GA1 ModusPonensForm.ga1).2.2.1
  let := (AutomorphicRepresentationsGL.incl le).toAlgebra
  exact Bridge.tr L le (.refl k) (.refl K) (fun _ => rfl) (h a ε r L)

end ArtinSoluble.H
