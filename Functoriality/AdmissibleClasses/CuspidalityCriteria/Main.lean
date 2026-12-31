import Functoriality.AdmissibleClasses.SolubleCase.Part08
import Functoriality.AdmissibleClasses.CuspidalityCriteria.Assembly
import Functoriality.AdmissibleClasses.IteratedClass.CyclicLifts
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace AdmissibleClasses.P.Y
structure CuspidalityCriterionFrame (𝒞 : Fld → Prop) : Prop where
  cm : ∀ (k : Fld) [NumberField k], IsTotallyReal k ∨ IsCMField k → 𝒞 k
  up : ∀ (k K : Fld) [NumberField k] (n : ℕ), 𝒞 k → _root_.SolubleTowers.PrimeCyclicTowerLe n k K → 𝒞 K
  join : ∀ (k k' : Fld) [NumberField k] [NumberField k'], 𝒞 k → 𝒞 k' → 𝒞 (k ⊔ k')
  tp : ∀ (K : Fld) [NumberField K], 𝒞 K → ∃ (F : Fld) (_ : NumberField F) (h : F ≤ K), _root_.SolubleTowers.HasTensorProducts h
  t4 : ∀ (K : Fld) [NumberField K], 𝒞 K → ∀ π : UC K, CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π
  mix : ∀ (K K' : Fld) [NumberField K] [NumberField K'], K ≤ K' → 𝒞 K → 𝒞 K' → _root_.SolubleTowers.N.AIx K K' ∧ _root_.SolubleTowers.N.BCx K K'
  tensorSpherical : ∀ (K : Fld) [NumberField K], 𝒞 K → _root_.AdmissibleField.In.TensorSphericalEverywhere K
def AdM (𝒞 : Fld → Prop) (K : Type) [Field K] : Prop := ∀ (k : Fld) [NumberField k] (σ : k ≃+* K), 𝒞 k
@[reducible] def cl (𝒞 : Fld → Prop) : AdmissibleFieldClass := ⟨𝒞, fun K _ => AdM 𝒞 K⟩
variable {𝒞 : Fld → Prop}
theorem number_field_class_frame_of_criterion_frame (Y : CuspidalityCriterionFrame 𝒞) : @NumberFieldClassFrame (cl 𝒞) :=
  @NumberFieldClassFrame.mk (cl 𝒞) Y.up Y.cm Q.aCa Q.infAa fun k _ a => let ⟨_, _, h, t⟩ := Y.tp k a; _root_.SolubleTowers.NonUnitaryCyclicLifts.weak_tensor_of_tensor _root_.SolubleTowers.M.I h t
theorem tempered_at_spherical_ofUnitaryCusp (H : _root_.AdmissibleField.Prerequisites₂) {K : Fld} [NumberField K] {σ : UC K} (T : TotallyRealAndCMFunctoriality.Tempered σ) {v} (s : SphI {TotallyRealFunctoriality.ofUnitaryCusp σ} v) :
    CMBaseChange.Tp {TotallyRealFunctoriality.ofUnitaryCusp σ} v := ((H.smf H.Z).2 K (TotallyRealFunctoriality.ofUnitaryCusp σ) v σ.2.2).2.2.2 (s _ (Multiset.mem_singleton_self _)) |>.1 (T.1 v)
theorem second_assembled_auxiliary_statement (H : _root_.AdmissibleField.Prerequisites₂) (Y : CuspidalityCriterionFrame 𝒞) : @AdmissibleClasses.P.SO.SolubleSphericalTemperedness (cl 𝒞) := by
  intro K _ X a uX tX v s
  refine ⟨s, fun α m => ?_⟩
  obtain ⟨ρ, mρ, m⟩ := Multiset.mem_bind.1 m
  have t := tempered_at_spherical_ofUnitaryCusp H (Y.t4 K a ⟨ρ.1, ρ.2, uX ρ mρ⟩ (_root_.SolubleTowers.AlmostEverywhereTempered.tempered_ae_of_mem mρ tX)) (v := v) (isobaric_spherical_singleton_iff.2 (s ρ mρ))
  exact t.2 α (by rw [isobaric_satake_singleton]; exact m)
end AdmissibleClasses.P.Y
