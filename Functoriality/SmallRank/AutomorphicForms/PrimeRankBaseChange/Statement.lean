import Functoriality.SmallRank.Statements.Ramanujan.Temperedness
import Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Functoriality.SmallRank.RealGroups.UnitaryExponents.PartialSums
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
def Adj : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) (A C : Isob F) (A' B : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit C →
  AutomorphicTensorProduct.Unit A' → AutomorphicTensorProduct.Unit B → WBC h A A' → IsWeakAutomorphicInduction h B C → ipI C A = ipI B A'
def ResInd : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (g : GalOver F K) (C : Isob F) (B C' : Isob K), AutomorphicTensorProduct.Unit B →
  AutomorphicTensorProduct.Unit C → AutomorphicTensorProduct.Unit C' → IsWeakAutomorphicInduction g.1 B C → WBC g.1 C C' → ∀ ρ ∈ C', ∃ b ∈ B, ρ.rk = b.rk
def TotallyRealGaloisClosure : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] [IsTotallyReal K], F ≤ K →
  ∃ (L : Fld) (_ : NumberField L), IsTotallyReal L ∧ K ≤ L ∧ GalOver F L
def BcF : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K),
  (∀ (A : Isob F) (A' : Isob K), WBC h A A' → rank A' = rank A) ∧
  (∀ (A B : Isob F) (A' B' : Isob K), WBC h A A' → WBC h B B' → WBC h (A + B) (A' + B')) ∧
  (∀ (A : Isob F) (A' : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → WBC h (dualI A) (dualI A')) ∧
  ∀ (L : Fld) [NumberField L] (h' : K ≤ L) (A : Isob F) (A' : Isob K) (A'' : Isob L), WBC h A A' → WBC h' A' A'' →
    WBC (h.trans h') A A''
def InfinitesimalCharacterBaseChange₂ : Prop := (∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsTotallyReal K] (h : F ≤ K) (A : Isob F)
    (A' : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))) ∧
  ∀ (K : Fld) [NumberField K] [IsTotallyReal K] (b : CF K), b.f.Unitary → b.rk = 1 → ∀ φ, ∀ z ∈ b.f.inf φ, z.re = 0
def One : Prop := ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsTotallyReal K] (h : F ≤ K) (a : CF F)
  (A' : Isob K), a.f.Unitary → a.rk.Prime → (∃ φ, ∃ z ∈ a.f.inf φ, z.re ≠ 0) → AutomorphicTensorProduct.Unit A' → WBC h {a} A' → A'.card = 1
def OneOf : Prop := BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → TotallyRealFunctoriality.WeakInductionRealOrCM → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → Adj → ResInd → TotallyRealGaloisClosure → BcF → InfinitesimalCharacterBaseChange₂ → One
def ExactCuspidalBaseChange : Prop := ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsTotallyReal K] (h : F ≤ K) (π : UC F),
  π.1.1.Prime → (∃ φ, ∃ z ∈ π.1.2.inf φ, z.re ≠ 0) → ∃ π' : UC K, π'.1.1 = π.1.1 ∧ WBC h {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp π'} ∧
    TotallyRealAndCMFunctoriality.IsRes h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π')
end
section
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg
open CharactersWithLocalConditions (Fld)
def R6c (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [NumberField K] [Algebra F K] : Prop := ∀ π : UC F,
  π.1.1.Prime → (∃ τ, ∃ z ∈ inf π τ, z.re ≠ 0) → ∃ π' : UC K, π'.1.1 = π.1.1 ∧
  (∀ w : Pl K, sph π (w.under (𝓞 F)) → sph π' w ∧ sat π' w = (sat π (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F))) ∧
  ∀ τ : K →+* ℂ, inf π' τ = inf π (τ.comp (algebraMap F K))
def BaseChangeTransferStatement : Prop := UnramifiedParameterSatakeMatch → IsobaricParameterSatakeMatch → UnramifiedParameterRestriction₂ → ExactCuspidalBaseChange → ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsTotallyReal K]
  [Algebra F K], Inc F K → R6c F K
def CuspidalBaseChangeConclusion : Prop := Tr → Mod → DnF → Up → (∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsTotallyReal K]
  [Algebra F K], Inc F K → R6c F K) → BaseChangeCuspidalPrimeRank
end
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace BaseChangeInfinitePlaces
variable {k : Fld} [NumberField k]
theorem auxMultisetMap_add (s t : Multiset (ℤ × ℂ)) : pz (s + t) = pz s + pz t := Multiset.map_add _ _ _
theorem restrictRealToComplex_add (s t : Multiset (SymmetricPowerDeduction.RI × ℝ)) : restrictRealParameterToComplex (s + t) = restrictRealParameterToComplex s + restrictRealParameterToComplex t := Multiset.add_bind _ _ _
theorem infinitesimalChar_eq_of_isReal (A : Isob k) (φ : k →+* ℂ) (r : (InfinitePlace.mk φ).IsReal) :
    isobaricInfinitesimalCharacter A φ = pz (restrictRealParameterToComplex (TotallyRealFunctoriality.realParameterOfSum A ⟨_, r⟩)) := by
  induction A using Multiset.induction_on with
  | empty => simp [isobaricInfinitesimalCharacter, TotallyRealFunctoriality.realParameterOfSum, pz, restrictRealParameterToComplex]
  | cons a s ih =>
    simp only [isobaricInfinitesimalCharacter, TotallyRealFunctoriality.realParameterOfSum, Multiset.cons_bind] at ih ⊢
    rw [ih, restrictRealToComplex_add, auxMultisetMap_add, Cusp.inf, dif_pos r]
theorem re_zero (b : CF k) (hu : b.f.Unitary) (h1 : b.rk = 1) (w : RP k) (z : ℂ) (hz : z ∈ pz (restrictRealParameterToComplex (b.f.parR w))) :
    z.re = 0 := by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨a, ha, hm⟩ := Multiset.mem_bind.1 hx
  have par := (LocalHarmonicAnalysis.parR_iff b.f w _).2 rfl
  have m := RankinSelbergTheory.UnitaryExponents.msR hu w par a ha
  have d : SymmetricPowerDeduction.Loc.parameterDim (l := WeilDeligneTheory.locR) (b.f.parR w) = 1 := (AutomorphicRepresentationsGL.parR_dim par).trans h1
  rw [h1] at m
  have a0 : a.2 = 0 := by simpa using m
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
  rw [ht] at d
  obtain ⟨c | c, y⟩ := a
  · simp at hm
    subst hm
    simpa using a0
  · simp [SymmetricPowerDeduction.Loc.parameterDim, WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.dim] at d
    omega
end BaseChangeInfinitePlaces
open BaseChangeInfinitePlaces
theorem infinitesimalCharacterBaseChange_holds (I : AutomorphicTensorProduct.In) (r : TotallyRealFunctoriality.ReRes) : InfinitesimalCharacterBaseChange₂ := by
  refine ⟨fun F K _ tF _ tK h A A' uA uA' W φ => ?_, fun K _ tK b hu h1 φ z hz => ?_⟩
  · have rK := tK.isReal (InfinitePlace.mk φ)
    have rF := tF.isReal (InfinitePlace.mk (φ.comp (incl h)))
    rw [infinitesimalChar_eq_of_isReal A' φ rK, infinitesimalChar_eq_of_isReal A _ rF,
      (r F K h A A' (.inl tK) uA uA' W).1 ⟨_, rF⟩ ⟨_, rK⟩ (InfinitePlace.comap_mk _ _)]
  · rw [Cusp.inf, dif_pos (tK.isReal _)] at hz
    exact re_zero b hu h1 _ z hz
end CyclicBaseChange
end
end
