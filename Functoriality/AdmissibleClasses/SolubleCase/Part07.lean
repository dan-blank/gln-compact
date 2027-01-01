import Functoriality.AdmissibleClasses.SolubleCase.Part06
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.InducedCharacters
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.ExactTensorProducts
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.ExactCyclicLifts
import Functoriality.SmallRank.Assembly.SolubleTransfers.ExactLifts
namespace AdmissibleClasses.P.SO.N
export _root_.SolubleTowers.N (wS IsExactBaseChange₂ IsExactInduction)
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
open NumberField
open Filter
open scoped Classical Pointwise
noncomputable section
namespace SO.N
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
def AdmissibleRealizationComparison : Prop := ∀ (F : Fld) [NumberField F] (A : Isob F) (R R' : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver F)), Adm F →
  LocalLanglandsCorrespondence.Real A (fun P => LocalLanglandsCorrespondence.RR R P - LocalLanglandsCorrespondence.RR R' P) → ∀ P, P.IsMaximal → wS A P + LocalLanglandsCorrespondence.RR R' P = LocalLanglandsCorrespondence.RR R P
def WeakImpliesExactCyclicLift : Prop := Cyc fun k k' _ _ _ _ _ _ C => Adm k → ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  (WBC C.le A A' → IsExactBaseChange₂ k' A A') ∧ (IsWeakAutomorphicInduction C.le A' A → IsExactInduction k A' A)
end SO.N
end
end
end AdmissibleClasses.P

namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
open NumberField
open Filter
open scoped Classical Pointwise
noncomputable section
namespace SO.N
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
def LocalFamiliesSpanOverAdmissible : Prop := ∀ (F : Fld) [NumberField F] P hP, Adm F → LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam F P hP)
end SO.N
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
open NumberField
open Filter
open scoped Classical Pointwise
noncomputable section
namespace SO.N
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
def T3n : Prop := ∀ (F : Fld) [NumberField F] (X Z B : Isob F), Adm F → AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B → wS B = wS X * wS Z
end SO.N
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.InducedRealizationSpan
export _root_.SolubleTowers.InducedMonomialMatrices (ind_mat cg normal_conj extendChar_of_mem sol_of term)
end AdmissibleClasses.P.SO.InducedRealizationSpan
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (FiniteOrderCharactersWithComponents)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.N
export _root_.SolubleTowers.N (LocalExtensionGlobalisation)
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P.SO.N
export _root_.SolubleTowers.N (SpanningFamilyReciprocity cS)
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
open NumberField
open Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.N
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open _root_.LocalLanglandsCorrespondence
open _root_.LocalLanglandsCorrespondence.virtualInductionSum_of_inputs
open _root_.LocalLanglandsCorrespondence.pg
theorem _root_.AdmissibleClasses.P.SO.InducedRealizationSpan.xV0 (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (sT : LocalFamiliesSpanOverAdmissible) (rS : SpanningFamilyReciprocity) : AdmissibleRealizationComparison := by
  intro k _ S F F' tc R P hP
  have A := galA
  have B := M.gb
  have h1 := M.ml
  have h2 := M.mg
  have h3 := M.me
  have h4 := M.mm
  have RS : RecS := recS A
  obtain ⟨s, hs⟩ := Z (PolarisedDeformation.pt k P hP)
  have gp : GoodPsi (PolarisedDeformation.pt k P hP) (psi _) := WeilDeligneTheory.F.psi_good _
  have pre := M.pg I k P hP
  have spn := sT k P hP tc
  have wS' : wI (PolarisedDeformation.pt k P hP) S = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP S P hP) := rect.isobaricChar_eq_sum_isobaricSupport Z I.glob RS (PolarisedDeformation.pt k P hP) S
  have iw : IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) S) := recs.isWeilChar_paramChar _
  have e₀ : wS S P = wI (PolarisedDeformation.pt k P hP) S := dif_pos hP
  rw [e₀]
  refine eq_of_pair A pre spn (isWeilChar_add_dim_add A iw (ic_dg_RR A h1 F' P hP)) (ic_dg_RR A h1 F P hP) ?_
  rintro _ ⟨Sg, Fg, Rg, rfl⟩ μ kμ
  obtain ⟨F₁, e₁⟩ := ex_mul h4 F' Fg
  obtain ⟨F₂, e₂⟩ := ex_mul h4 F Fg
  obtain ⟨a, b, a0, b0, e⟩ := deligneGamma_inducedCharSum_mul_proportional (P := P) (hP := hP) I A B h1 h2 h3 R.1 Rg.1 R Rg e₁ e₂
  have rg : RR Fg P = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP Sg P hP) := (rS _ _ _ pre spn _ (Sp.base _ ⟨Sg, Fg, Rg, rfl⟩)).2
  have cS := cus_sP_holds S P hP
  have cg := cus_sP_holds Sg P hP
  have gm : ∀ z, multisetGammaFactor ((sP S P hP).map (tw μ)) (sP Sg P hP) (psi _) z =
      gD (PolarisedDeformation.pt k P hP) (psi _) (wI (PolarisedDeformation.pt k P hP) S * RR Fg P * chQ _ μ) z := fun z => by
    rw [continuous_galois_character_reciprocity.gmM A B Z hs gp (cS.tw kμ) cg, continuous_galois_character_reciprocity.W_tw Z hs cS kμ, ← wS', ← rg]
    congr 1
    ring
  have ig := ic_dg_RR A h1 Fg P hP
  have i0 := isCharacter_chQ A kμ
  have i1 := isWeilChar_mul_dim_mul A (isWeilChar_mul_dim_mul A iw ig) i0
  have i2 := isWeilChar_mul_dim_mul A (isWeilChar_mul_dim_mul A (ic_dg_RR A h1 F' P hP) ig) i0
  refine virtualInductionSum_of_inputs.trivialMult_eq_of_deligneGamma_proportional A B gp (isWeilChar_mul_dim_mul A (isWeilChar_mul_dim_mul A (isWeilChar_add_dim_add A iw (ic_dg_RR A h1 F' P hP)) ig) i0)
    (isWeilChar_mul_dim_mul A (isWeilChar_mul_dim_mul A (ic_dg_RR A h1 F P hP) ig) i0) a0 b0 ((MeromorphicEq.of_eq fun z => ?_).trans (e μ kμ))
  rw [gm, add_mul, add_mul, iso.deligneGamma_add B gp i1 i2]
  rfl
end SO.N
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
namespace SO.N
theorem xV (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (sT : LocalFamiliesSpanOverAdmissible) (rS : SpanningFamilyReciprocity) : AdmissibleRealizationComparison := InducedRealizationSpan.xV0 I Z sT rS
end SO.N
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.N
export _root_.SolubleTowers.N (CharacterSystemRestriction)
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P.SO.N.TensorLocalParameters
export _root_.SolubleTowers.N.ExactTensorProducts (rf rt weilSystem_eq_localChar_of_isMaximal weilSystem_eq_zero_of_not_isMaximal)
end AdmissibleClasses.P.SO.N.TensorLocalParameters
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
open NumberField
open Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.N
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
namespace TensorLocalParameters
open _root_.LocalLanglandsCorrespondence
open _root_.LocalLanglandsCorrespondence.t3s
variable {k K : Fld} [NumberField k] [NumberField K]
section main
variable (I : AutomorphicTensorProduct.In) (h : SupercuspidalCorrespondenceExists) (hS : LocalFamiliesSpanOverAdmissible) (hR : SpanningFamilyReciprocity)
include I h hS hR
theorem gen (b : Adm k) {P : Ideal Zb} (hP : P.IsMaximal) {X : Isob k} {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real X (RR F)) :
    wI (PolarisedDeformation.pt k P hP) X = RR F P := by
  have m : ((sP X P hP, RR F P) : SupportCharacterPair (PolarisedDeformation.pt k P hP)) ∈ Fam k P hP := ⟨X, F, R, rfl⟩
  have r := hR (PolarisedDeformation.pt k P hP) (psi _) (Fam k P hP) (M.pg I k P hP) (hS k P hP b) _ (Sp.base _ m)
  exact (isobaricChar_eq_sum_bind_support h (PolarisedDeformation.pt k P hP) X).trans r.2.symm
theorem localTrace_weakTensor_eq_mul (t : TPu) (b : Adm k) {P : Ideal Zb} (hP : P.IsMaximal) {Z Ag C : Isob k} {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real Ag (RR F))
    (W : IsWeakTensorProduct₂ Ag Z C) : wI (PolarisedDeformation.pt k P hP) C = RR F P * wI (PolarisedDeformation.pt k P hP) Z := by
  have ic : ∀ Y : Isob k, IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) Y) := fun Y => recs.isWeilChar_paramChar _
  refine eq_of_span galA (M.pg I k P hP) (hS k P hP b) (ic C)
    ((gen I h hS hR b hP R) ▸ iso.isWeilChar_mul_of_properties galA (ic Ag) (ic Z)) fun p hp μ kμ => ?_
  obtain ⟨A', F', R', rfl⟩ := hp
  obtain ⟨D, uD, WD⟩ := t k (Or.inl b) Ag A' R.1 R'.1 (sat_norm I R)
  obtain ⟨F'', eF⟩ := pg.ex_mul M.mm F F'
  have RD := real_of_wTen R R' uD WD eF
  have gD' := gen I h hS hR b hP RD
  have gA := gen I h hS hR b hP R'
  have e : ∀ᶠ v in cofinite, tens (satI C v) (satI A' v) = tens (satI Z v) (satI D v) := by
    filter_upwards [W, WD] with v a c
    rw [a, c, ← tens_assoc]
    congr 1
    simp only [tens, ← Multiset.bind_singleton]
    rw [Multiset.bind_bind]
    simp only [mul_comm]
  have key := gam_m1 galA M.gb h rf (finitePlaceGammaComparison_of_inputs I) e P hP μ kμ
  rw [gD', eF P hP, gA] at key
  convert key using 2 <;> ring
theorem local_parameter_mul_of_admissible_weak_tensor (t : TPu) (b : Adm k) {P : Ideal Zb} (hP : P.IsMaximal) {X Z Bf : Isob k} (uZ : AutomorphicTensorProduct.Unit Z) (W : IsWeakTensorProduct₂ X Z Bf) :
    wI (PolarisedDeformation.pt k P hP) Bf = wI (PolarisedDeformation.pt k P hP) X * wI (PolarisedDeformation.pt k P hP) Z := by
  have ic : ∀ Y : Isob k, IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) Y) := fun Y => recs.isWeilChar_paramChar _
  refine eq_of_span galA (M.pg I k P hP) (hS k P hP b) (ic Bf) (iso.isWeilChar_mul_of_properties galA (ic X) (ic Z))
    fun p hp μ kμ => ?_
  obtain ⟨A', F', R', rfl⟩ := hp
  obtain ⟨C, -, WC⟩ := t k (Or.inl b) A' Z R'.1 uZ (sat_norm I R')
  have gC := localTrace_weakTensor_eq_mul I h hS hR t b hP R' WC
  have gA := gen I h hS hR b hP R'
  have e : ∀ᶠ v in cofinite, tens (satI Bf v) (satI A' v) = tens (satI X v) (satI C v) := by
    filter_upwards [W, WC] with v a c
    rw [a, c, tens_assoc]
    congr 1
    simp only [tens, ← Multiset.bind_singleton]
    rw [Multiset.bind_bind]
    simp only [mul_comm]
  have key := gam_m1 galA M.gb h rf (finitePlaceGammaComparison_of_inputs I) e P hP μ kμ
  rw [gC, gA] at key
  convert key using 2 <;> ring
open _root_.LocalLanglandsCorrespondence.CharacterInduction
theorem testElement (b : Adm k) (v : AutomorphicTensorProduct.Pl k) :
    SeparatesCharacters (ptV k v) {τ | ∃ (T : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real T (RR F) ∧ τ = wV T v} := by
  have t : SeparatesCharacters (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max) {τ | ∃ (T : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real T (RR F) ∧ τ = wV T v} :=
    fun n n' θ θ' i i' e => by
    refine virtualInductionSum_of_inputs.eq_of_pair galA (M.pg I k _ _) (hS k _ _ b) i i' ?_
    rintro _ ⟨T, F, R, rfl⟩
    exact e _ ⟨T, F, R, (gen I h hS hR b _ R).symm.trans (wI_pt_eq_wV T v)⟩
  exact ParameterRestrictionInduction₂.pt_eq (ptV k v) ▸ t
theorem local_automorphic_induction_of_weak (b : Adm k) (b' : Adm K) (l : k ≤ K) (bc : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC l A A') (v : AutomorphicTensorProduct.Pl k)
    {A' : Isob K} {A : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uA : AutomorphicTensorProduct.Unit A) (W : IsWeakAutomorphicInduction l A' A) : AIv l A' A v := by
  refine localInduction_of_baseChange_restriction ⟨h, I, galA, M.gb⟩ (testElement I h hS hR b v) ?_ uA' uA W
  rintro _ ⟨T, F, R, rfl⟩
  obtain ⟨T', u', b₁⟩ := bc T R.1
  obtain ⟨F', e⟩ := tg.res_F M.mr l F
  refine ⟨T, T', R.1, u', b₁, rfl, fun w m => (baseChangeAtPlace_iff h rt m (ptV K w).max (pt_v w) T T').1 ?_⟩
  rw [BaseChangeAtPlace, gen I h hS hR b' _ (realises_restrict_of_weakBaseChange l b₁ u' R e), gen I h hS hR b _ R, e]
theorem xbc (b : Adm k) (b' : Adm K) (l : k ≤ K) (bc : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC l A A')
    (ai : ∀ B : Isob K, AutomorphicTensorProduct.Unit B → ∃ C, AutomorphicTensorProduct.Unit C ∧ IsWeakAutomorphicInduction l B C) {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A')
    (W : WBC l A A') : IsExactBaseChange₂ K A A' := by
  refine ⟨uA', funext fun P => ?_⟩
  by_cases hP : P.IsMaximal
  · have m : (PolarisedDeformation.pt K P hP).v ∈ ov l (PolarisedDeformation.pt k P hP).v := AutomorphicTensorProduct.mem_placesOver₅.2 (PolarisedDeformation.ke.under_place_point_of_le k K P hP l)
    have q := (baseChangeAtPlace_iff h rt m hP rfl A A').2 (localBaseChange_of_induction ⟨h, I, galA, M.gb⟩ m (testElement I h hS hR b' _)
      (by rintro _ ⟨T, F, R, rfl⟩; exact ⟨T, R.1, rfl⟩) (fun B uB => by
        obtain ⟨C, uC, wC⟩ := ai B uB
        exact ⟨C, uC, wC, local_automorphic_induction_of_weak I h hS hR b b' l bc _ uB uC wC⟩) uA uA' W)
    rw [CharacterSystemRestriction, weilSystem_eq_localChar_of_isMaximal A hP, weilSystem_eq_localChar_of_isMaximal A' hP]
    exact q
  · rw [CharacterSystemRestriction, weilSystem_eq_zero_of_not_isMaximal A hP, weilSystem_eq_zero_of_not_isMaximal A' hP, tg.restrictChar_zero]
end main
end TensorLocalParameters
end SO.N
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
open NumberField
open IsDedekindDomain
open Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.N
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
theorem t3n (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (hS : LocalFamiliesSpanOverAdmissible) (hR : SpanningFamilyReciprocity) (t : TPu) : T3n := by
  intro F _ X Y B b uX uY W
  refine funext fun P => ?_
  by_cases hP : P.IsMaximal
  · rw [Pi.mul_apply, TensorLocalParameters.weilSystem_eq_localChar_of_isMaximal B hP, TensorLocalParameters.weilSystem_eq_localChar_of_isMaximal X hP, TensorLocalParameters.weilSystem_eq_localChar_of_isMaximal Y hP]
    exact TensorLocalParameters.local_parameter_mul_of_admissible_weak_tensor I Z hS hR t b hP uY W
  · rw [Pi.mul_apply, TensorLocalParameters.weilSystem_eq_zero_of_not_isMaximal B hP, TensorLocalParameters.weilSystem_eq_zero_of_not_isMaximal X hP, zero_mul]
end SO.N
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.N
export _root_.SolubleTowers.N (WsA)
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P.SO.Md
export _root_.SolubleTowers.InductionAlongTowers (hasAutomorphicInduction_of_unitary)
end AdmissibleClasses.P.SO.Md
namespace AdmissibleClasses.P.SO.N.TensorLocalParameters
export _root_.SolubleTowers.N.ExactTensorProducts (characterSystem_eq_induced_of_twist_eq)
end AdmissibleClasses.P.SO.N.TensorLocalParameters
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
open NumberField
open Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.N
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
theorem xC (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (hS : LocalFamiliesSpanOverAdmissible) (hR : SpanningFamilyReciprocity) (ac : ArthurClozelCyclic) (tw : TwF) (W : WsA) : WeakImpliesExactCyclicLift := by
  intro k k' _ _ d s σ η C hd b A A' uA uA'
  have b' : Adm k' := adm_step C hd b
  obtain ⟨ai, bc, -⟩ := ac k k' d s σ η C hd ((tw.2.2.2.2.2.1 k).2.1 (Or.inl b))
  have x : ∀ {A : Isob k} {A' : Isob k'}, AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' → IsExactBaseChange₂ k' A A' := fun u u' w =>
    TensorLocalParameters.xbc I Z hS hR b b' C.le (SystemTensorProducts.exists_unitary_weakBaseChange I C.le bc) (fun B uB => by
      obtain ⟨X, a, c, -⟩ := Md.hasAutomorphicInduction_of_unitary C.le ai B uB
      exact ⟨X, a, c⟩) u u' w
  refine ⟨x uA uA', fun w => ⟨uA, ?_⟩⟩
  obtain ⟨hb, ht⟩ := ((I.p1 k k' d s σ η C hd A A A' A' uA uA uA' uA').2.1).1 w
  exact TensorLocalParameters.characterSystem_eq_induced_of_twist_eq W C hd (x uA (BaseChangeAndInduction.TwistActionPoleCount.unit_orb σ d uA') hb).2 ht
end SO.N
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.M
export _root_.SolubleTowers.M (Z ws)
end AdmissibleClasses.P.SO.M
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (xH)
end AdmissibleClasses.P.SO
