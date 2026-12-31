import Functoriality.Bridges.Part01
import Functoriality.SmallRank.Assembly.SolubleTransfers.RankOneConverse
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FunctorialityAllFields
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.N
def FiniteOrderCharacterInduction (k : Fld) [NumberField k] : Prop :=
  ∀ c : LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver k, IsOfFinOrder c.χ.χ → ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction c.le (CMBaseChange.heckeCharIsobaric c.χ) A
def Spn (k : Fld) [NumberField k] : Prop := ∀ P hP, LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam k P hP)
namespace X
variable {k K : Fld} [NumberField k] [NumberField K]
section span
open LocalLanglandsCorrespondence (Sp sP RR hq)
open LocalLanglandsCorrespondence.gg InducedMonomialMatrices
theorem real_of_isWeakInduction (I : AutomorphicTensorProduct.In) (c : LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver k) {A : Isob k} (u : AutomorphicTensorProduct.Unit A) (W : IsWeakAutomorphicInduction c.le (CMBaseChange.heckeCharIsobaric c.χ) A) : LocalLanglandsCorrespondence.Real A (RR {c}) := by
  have e : c.R = RR {c} := funext fun P => SolubleTowers.InducedMonomialMatrices.character_local_eq_singleton c P
  exact e ▸ LocalLanglandsCorrespondence.real_of_weakAutInduction I LocalLanglandsCorrespondence.M.me c u W
theorem span (I : AutomorphicTensorProduct.In) (i : FiniteOrderCharacterInduction k) : Spn k := by
  intro P hP
  refine LocalLanglandsCorrespondence.spanL LocalLanglandsCorrespondence.galA LocalLanglandsCorrespondence.M.is _ _ _ (LocalLanglandsCorrespondence.M.pg I k P hP) ?_
  intro y θ₀ n le ic npos hn
  obtain ⟨K, M, hK, hM, ss, hD⟩ := SolubleTowers.N.globL k P hP y le
  have fM : FiniteDimensional ℚ M := ss.2.1
  have fK : FiniteDimensional ℚ K :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hM).toLinearMap (IntermediateField.inclusion hM).injective
  have : NumberField K := { to_finiteDimensional := fK }
  obtain ⟨eW, eI⟩ := LocalLanglandsCorrespondence.ga.congr (y := y) (y' := PolarisedDeformation.pt K P hP) le.2.symm hD.symm
  obtain ⟨χ₀, c₀, rfl⟩ := (LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) 1 1 θ₀ 0).2.2.2.2.2.2.1 ((eI 1 θ₀).1 ic)
  have f₀ : IsOfFinOrder χ₀ := fin_of_pow npos fun g hg => hn g (eW ▸ hg)
  obtain ⟨ξ, fξ, uξ, lξ⟩ := SolubleTowers.xH K (BaseChangeAndInduction.ov hK (PolarisedDeformation.pt k P hP).v) (ch1 (vp K P hP) χ₀) fun w _ => continuous_and_isOfFinOrder_ch1 c₀ f₀ w
  have e₀ : und hK (vp K P hP) = (PolarisedDeformation.pt k P hP).v := PolarisedDeformation.ke.under_place_point_of_le k K P hP hK
  have hξ : ∀ w, und hK w = (PolarisedDeformation.pt k P hP).v → w ≠ (PolarisedDeformation.pt K P hP).v → ξ.loc w = 1 := fun w a b =>
    (lξ w (AutomorphicTensorProduct.mem_placesOver₅.2 a)).trans (ch1_ne _ b)
  have hqξ : hq ξ P = chQ (PolarisedDeformation.pt K P hP) χ₀ := by
    rw [hq_eq_chQ ξ hP]
    exact congrArg _ ((lξ _ (AutomorphicTensorProduct.mem_placesOver₅.2 e₀)).trans (ch1_self _ _))
  rw [eW]
  have uo : UH (Hecke.one K) := LocalLanglandsCorrespondence.mr.unitary_hecke_one
  have u₂ : UH ((Hecke.one K).mul ξ) := LocalLanglandsCorrespondence.mr.unitary_hecke_mul uo uξ
  obtain ⟨A₁, v₁, W₁⟩ := i ⟨K, hK, Hecke.one K, uo⟩ IsOfFinOrder.one
  obtain ⟨A₂, v₂, W₂⟩ := i ⟨K, hK, (Hecke.one K).mul ξ, u₂⟩ (by
    have : ((Hecke.one K).mul ξ).χ = ξ.χ := MonoidHom.ext fun a => one_mul (ξ.χ a)
    show IsOfFinOrder ((Hecke.one K).mul ξ).χ
    rw [this]; exact fξ.1)
  have e : LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver.R ⟨K, hK, (Hecke.one K).mul ξ, u₂⟩ P + induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt K P hP).W (hq (Hecke.one K) P) =
      LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver.R ⟨K, hK, Hecke.one K, uo⟩ P + induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt K P hP).W (hq (Hecke.one K) P * hq ξ P) :=
    (LocalLanglandsCorrespondence.M.ml k ⟨K, hK, Hecke.one K, uo⟩ P hP).2 ξ u₂ hξ
  have t₁ : hq (Hecke.one K) P = WeilDeligneTheory.triv (PolarisedDeformation.pt K P hP).W := by
    rw [LocalLanglandsCorrespondence.mr.heckeLocalChar_one hP]; exact (LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) 0 0 0 0).2.2.2.2.2.1
  have t₂ : hq (Hecke.one K) P * hq ξ P = chQ (PolarisedDeformation.pt K P hP) χ₀ := by
    rw [LocalLanglandsCorrespondence.mr.heckeLocalChar_one hP, hqξ, ← ((LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) 0 0 0 0).2.2.2.2.1 1 χ₀ continuous_const).2.1]
    exact congrArg _ (MonoidHom.ext fun b => one_mul _)
  rw [t₂, t₁, SolubleTowers.InducedMonomialMatrices.character_local_eq_singleton ⟨K, hK, (Hecke.one K).mul ξ, u₂⟩, SolubleTowers.InducedMonomialMatrices.character_local_eq_singleton ⟨K, hK, Hecke.one K, uo⟩] at e
  exact fin2 (real_of_isWeakInduction I _ v₂ W₂) (real_of_isWeakInduction I _ v₁ W₁) hP e
end span
end X
variable (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists)
include I
include Z
end FunctorialityAllFields
