import Functoriality.SmallRank.AutomorphicForms.CMFields.GlobalInduction
import Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.QuadraticBaseChange
import Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.GaloisModel
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.Conjugation
import Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CMCharacters
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.GaloisCharacters
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquarePoles
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquareIsobaric
import Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.FinitePart
import Functoriality.SmallRank.PadicGroups.GelfandKazhdan.WhittakerUniqueness
import Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SphericalWhittaker
import Functoriality.SmallRank.AutomorphicForms.FourierExpansion.PartialWhittaker
import Functoriality.SmallRank.PadicGroups.GelfandKazhdan.Main
import Functoriality.SmallRank.Assembly.GlobalComparison.GammaFactors
import Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.IrreducibleFactor
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Functoriality.SmallRank.AutomorphicForms.ModelComparison.CasimirLaplacian
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.PoissonSummation
import Functoriality.SmallRank.PadicGroups.CasselmanShalika.CharacterFormula
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc WeilDeligneTheory NumberField
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k} {n m : ℕ}
lemma weilInductionComplexReal_map_neg (φ : Multiset (ℤ × ℂ)) : weilInductionComplexReal (φ.map fun a => (-a.1, a.2)) = weilInductionComplexReal φ := by
  simp [weilInductionComplexReal, Multiset.bind_map]
variable [IsTotallyReal k] [IsTotallyComplex k'] (C : CycExt k k' 2 s σ η)
include C
variable (B : T.LocInf) (hA : T.ArtinFiniteOrderGaloisToHeckeCharacter)
include B hA
end AutomorphicRepresentationsGL.CM
end
end
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc WeilDeligneTheory NumberField SymmetricPowerDeduction.AutomorphicData
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
namespace CM
theorem cyc_two (hC : T.CycOf) {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k')
    (i : (Gal k').relIndex (Gal k) = 2) : ∃ s σ η, CycExt k k' 2 s σ η := by
  obtain ⟨s, hs⟩ : ∃ s : Gal k, s ∉ (Gal k').subgroupOf (Gal k) := by
    by_contra! c
    rw [Subgroup.relIndex, (Subgroup.eq_top_iff' _).2 c] at i; simp at i
  refine ⟨s, hC _ _ 2 (fun g => if g ∈ Gal k' then 1 else Multiplicative.ofAdd 1) s Nat.prime_two h
    (fun a ha b hb => ?_) (fun g _ => ?_) s.2 (if_neg hs)⟩
  · have : a * b ∈ Gal k' ↔ (a ∈ Gal k' ↔ b ∈ Gal k') :=
      Subgroup.mul_mem_iff_of_index_two i (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    by_cases p : a ∈ Gal k' <;> by_cases q : b ∈ Gal k' <;> simp only [this, p, q] <;> simp
    decide
  · split_ifs with p <;> simp [p]
theorem exists_plus (K : Fld) [NumberField K] [IsCMField K] : ∃ E : SymmetricPowerDeduction.TotallyRealSubfield, E.K ≤ K ∧
    (Gal K).relIndex (Gal E.K) = 2 ∧ ∀ F : SymmetricPowerDeduction.TotallyRealSubfield, F.K ≤ K → F ≤ E := by
  let R : IntermediateField ℚ K := (maximalRealSubfield K).toIntermediateField fun x φ => by simp
  let e := IntermediateField.equivMap R K.val
  have tr : IsTotallyReal R := inferInstanceAs (IsTotallyReal (maximalRealSubfield K))
  have le : R.map K.val ≤ K := by rintro _ ⟨x, -, rfl⟩; exact x.2
  refine ⟨⟨R.map K.val, e.toLinearEquiv.finiteDimensional, IsTotallyReal.ofRingEquiv e.toRingEquiv⟩, le, ?_,
    fun F h x hx => ⟨⟨x, h hx⟩, fun φ => ?_, rfl⟩⟩
  · have := Subgroup.relIndex_mul_index (Gal_anti le)
    rw [gal_index, gal_index, ← e.toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank ℚ R K,
      show Module.finrank R K = 2 from Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield K) K,
      mul_comm] at this
    exact mul_left_cancel₀ Module.finrank_pos.ne' this
  · have := F.tr
    exact RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal (φ.comp (incl h))) ⟨x, hx⟩
theorem reP_IndF_eq_sum {F K : SymmetricPowerDeduction.TotallyRealSubfield} (h : F ≤ K) (φ : W0.Fam K) (v : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace F) :
    reP (InduceFamily h φ) v = ∑ u : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K with u.comap (SymmetricPowerDeduction.incl h) = v, reP φ u := by
  have r : ∀ {E} (φ : W0.Fam E) v, reP φ v = φ (.inr v) := fun φ v => Multiset.map_id' _
  simp only [r]
  symm
  refine Finset.sum_bij (fun w _ => .inr w) (fun w hw => ?_) (fun _ _ _ _ e => Sum.inr.inj e)
    (fun w hw => ?_) fun _ _ => (induceParameter_real h _ _ _).symm
  · simpa [SymmetricPowerDeduction.above, SymmetricPowerDeduction.below] using hw
  · rcases w with w | w
    · simp [SymmetricPowerDeduction.above, SymmetricPowerDeduction.below] at hw
    · exact ⟨w, by simpa [SymmetricPowerDeduction.above, SymmetricPowerDeduction.below] using hw, rfl⟩
end CM
end AutomorphicRepresentationsGL
end
end
