import Functoriality.SmallRank.Statements.RamanujanSelbergGL2.Statement
import Functoriality.SmallRank.Statements.ArtinConjecture.Statement
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Temperedness
import Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.NormCharacters
import Functoriality.SmallRank.NumberFields.Towers.CMFields
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Functoriality.SmallRank.LFunctions.EulerProductComparison.SpectralIdentityClassForm
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.BaseChangeSupport
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Functoriality.SmallRank.AutomorphicForms.WeightCongruences.AbstractCongruence
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Existence
import Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Functoriality.SmallRank.PadicGroups.TransportOfStructure.Classes
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
section
open Matrix
noncomputable section
namespace HilbertGaloisRepresentation
namespace ContragredientRepresentation
variable {K : Type} [Field K] {n : ℕ}

def invTranspose₂ (a : GL (Fin n) K) : GL (Fin n) K :=
  ⟨(a⁻¹).valᵀ, a.valᵀ, by rw [← transpose_mul]; simp, by rw [← transpose_mul]; simp⟩

theorem invTranspose_val₃ (a : GL (Fin n) K) : (invTranspose₂ a).val = (a⁻¹).valᵀ := rfl

end ContragredientRepresentation
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace HilbertGaloisRepresentation
def BrT : Prop := ∀ (K : Type) [Field K] [NumberField K] (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* K) (π : Cusp K (Fin 2)),
  QuaternionJacquetLanglands.IsWeightTwo π → ∃ π' : Cusp k (Fin 2), QuaternionJacquetLanglands.IsWeightTwo π' ∧ ∀ v α, AutomorphicRepresentationsGL.HeckeM (π.loc v) α → AutomorphicRepresentationsGL.HeckeM (π'.loc (AutomorphicRepresentationsGL.plE σ v)) α
end HilbertGaloisRepresentation
end
end
section
open NumberField IsDedekindDomain CharactersWithLocalConditions
open scoped Topology
noncomputable section
namespace HilbertGaloisRepresentation
namespace ContragredientRepresentation
section
open ArtinSatoTate.Tr
variable {F : Type} [Field F] [NumberField F] {L : Fld} [NumberField L] (e : F ≃+* L)
  (E : AlgebraicClosure F ≃+* Qb)
  (h : ∀ a, E (algebraMap F (AlgebraicClosure F) a) = algebraMap L Qb (e a))

def T : Gal(AlgebraicClosure F/F) →* G := (AlgEquiv.restrictScalarsHom ℚ).comp (cjM e E h).toMonoidHom

theorem T_apply (g : Gal(AlgebraicClosure F/F)) (x : Qb) : T e E h g x = E (g (E.symm x)) := rfl

theorem T_mem (g : Gal(AlgebraicClosure F/F)) : T e E h g ∈ CharactersWithLocalConditions.Gal L := by
  show T e E h g ∈ IntermediateField.fixingSubgroup L
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact (cjM e E h g).commutes ⟨x, hx⟩

theorem T_surj (g : G) (hg : g ∈ CharactersWithLocalConditions.Gal L) : ∃ τ, T e E h τ = g := by
  refine ⟨(cjM e E h).symm (IntermediateField.fixingSubgroupEquiv L ⟨g, hg⟩), ?_⟩
  ext x
  show cjM e E h ((cjM e E h).symm _) x = g x
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem T_cont : Continuous (T e E h) := by
  refine continuous_of_continuousAt_one (T e E h) ?_
  intro U hU
  have hU' : U ∈ 𝓝 (1 : G) := by simpa [ContinuousAt] using hU
  obtain ⟨M, fin, hM⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU'
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℚ M).FG)
  have hO : (⋂ y ∈ S, (MulAction.stabilizer Gal(AlgebraicClosure F/F) (E.symm (y : Qb)) :
      Set Gal(AlgebraicClosure F/F))) ∈ 𝓝 1 :=
    (Filter.biInter_finset_mem S).2 fun y _ => (stabilizer_isOpen_of_isIntegral _).mem_nhds (one_mem _)
  refine Filter.mem_map.2 (Filter.mem_of_superset hO ?_)
  intro g hg
  show T e E h g ∈ U
  apply hM
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  have hg' : ∀ y ∈ S, g (E.symm (y : Qb)) = E.symm (y : Qb) := by
    intro y hy
    have := Set.mem_iInter₂.1 hg y hy
    simpa using this
  have key : ((T e E h g).toLinearMap ∘ₗ M.val.toLinearMap) = M.val.toLinearMap := by
    refine LinearMap.ext_on hS ?_
    intro y hy
    simp [T_apply, hg' y hy]
  intro x hx
  exact congrArg (fun f => f (⟨x, hx⟩ : M)) key

abbrev IntegersAlgebraicClosureEquiv : 𝓞 (AlgebraicClosure F) ≃+* Zb := RingOfIntegers.mapRingEquiv E

theorem T_smul (g : Gal(AlgebraicClosure F/F)) (x : Zb) : T e E h g • x = IntegersAlgebraicClosureEquiv E (g • (IntegersAlgebraicClosureEquiv E).symm x) := by
  apply RingOfIntegers.ext
  show E (g (E.symm (x : Qb))) = E (g (E.symm (x : Qb)))
  rfl

abbrev PrimeImageInClosure (P : Ideal (𝓞 (AlgebraicClosure F))) : Ideal Zb := P.comap (IntegersAlgebraicClosureEquiv E).symm

include h in
theorem under_Pm_eq {v : ArtinSatoTate.Pl F} {v' : ArtinSatoTate.Pl L} (hv : v' = plE (RingOfIntegers.mapRingEquiv e) v)
    (P : Ideal (𝓞 (AlgebraicClosure F))) (hl : P.LiesOver v.asIdeal) : (PrimeImageInClosure E P).under (𝓞 L) = v'.asIdeal := by
  subst hv
  apply Ideal.ext
  intro a
  show (IntegersAlgebraicClosureEquiv E).symm (algebraMap (𝓞 L) Zb a) ∈ P ↔ (RingOfIntegers.mapRingEquiv e).symm a ∈ v.asIdeal
  rw [mapRingEquiv_symm_algebraMap e E h, hl.over]
  rfl

theorem isMaximal_of_under_eq {v' : ArtinSatoTate.Pl L} (P' : Ideal Zb) [P'.IsPrime] (hu : P'.under (𝓞 L) = v'.asIdeal) : P'.IsMaximal := by
  have : v'.asIdeal.IsMaximal := v'.isMaximal
  refine CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := 𝓞 L) P' ?_
  show (P'.under (𝓞 L)).IsMaximal
  rw [hu]
  infer_instance

theorem pt_v {v' : ArtinSatoTate.Pl L} (P' : Ideal Zb) (hP : P'.IsMaximal) (hu : P'.under (𝓞 L) = v'.asIdeal) :
    (PolarisedDeformation.pt L P' hP).v = v' := HeightOneSpectrum.ext hu

theorem residueCard_eq_absNorm₁₁ {v' : ArtinSatoTate.Pl L} (P' : Ideal Zb) (hu : P'.under (𝓞 L) = v'.asIdeal) :
    GaloisComparison.qq L P' = Ideal.absNorm v'.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, GaloisComparison.qq, hu]

theorem T_mem_Ine_inf_Gal (P : Ideal (𝓞 (AlgebraicClosure F))) (g : Gal(AlgebraicClosure F/F))
    (hg : ∀ x : 𝓞 (AlgebraicClosure F), g • x - x ∈ P) : T e E h g ∈ Ine (PrimeImageInClosure E P) ⊓ CharactersWithLocalConditions.Gal L := by
  refine ⟨fun x => ?_, T_mem e E h g⟩
  rw [Submodule.mem_toAddSubgroup, Ideal.mem_comap, map_sub, T_smul, RingEquiv.symm_apply_apply]
  exact hg _

theorem T_frob {v : ArtinSatoTate.Pl F} {v' : ArtinSatoTate.Pl L} (hv : v' = plE (RingOfIntegers.mapRingEquiv e) v)
    (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v) : IsFrob L (PrimeImageInClosure E Φ.P) (T e E h Φ.σ) := by
  refine ⟨T_mem e E h _, fun x => ?_⟩
  have hq := residueCard_eq_absNorm₁₁ (PrimeImageInClosure E Φ.P) (under_Pm_eq e E h hv Φ.P Φ.lies)
  rw [GaloisComparison.qq] at hq
  rw [hq, norm_tr e hv, Ideal.mem_comap, map_sub, map_pow, T_smul, RingEquiv.symm_apply_apply]
  exact Φ.frob _

end

theorem exists_pair (F : Type) [Field F] [NumberField F] : ∃ (L : Fld) (_ : NumberField L) (e : F ≃+* L)
    (E : AlgebraicClosure F ≃+* Qb), ∀ a, E (algebraMap F (AlgebraicClosure F) a) = algebraMap L Qb (e a) := by
  let f : F →ₐ[ℚ] Qb := IsAlgClosed.lift
  let L : Fld := f.fieldRange
  let e : F ≃+* L := (AlgEquiv.ofInjectiveField f).toRingEquiv
  have nf : NumberField L := NumberField.of_ringEquiv F L e
  let _ : Algebra F Qb := f.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F Qb := ⟨inferInstance, inferInstance⟩
  let E := IsAlgClosure.equiv F (AlgebraicClosure F) Qb
  refine ⟨L, nf, e, E.toRingEquiv, fun a => ?_⟩
  exact E.commutes a

theorem placeEquiv_eq_mapRingEquiv {F : Type} [Field F] [NumberField F] {L : Fld} [NumberField L] (σ : L ≃+* F) (v : ArtinSatoTate.Pl F) :
    AutomorphicRepresentationsGL.plE σ v = ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ.symm) v := by
  apply HeightOneSpectrum.ext
  ext a
  exact Iff.rfl

end ContragredientRepresentation
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField Classical
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
noncomputable section
namespace HilbertGaloisRepresentation.HilbertFormLemmas
section
variable {k k' : Fld} [NumberField k] [NumberField k']

theorem split (d : HilbertGaloisRepresentation.A.CMQuaternionData) {F : Fld} [NumberField F] [IsTotallyReal F] (hF : F ≤ d.F) (P : Ideal Zb)
    (hP : P.IsMaximal) (hD : Dec P ⊓ Gal F ≤ Gal d.K) : conjPlace d.K (d.placeUnder₈ P hP) ≠ d.placeUnder₈ P hP := by
  have kp : F ≤ PolarisedDeformation.kp d.K := PolarisedDeformation.kb.maximalReal_eq_maximalReal d.K ▸ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.le_realSubfield_of_isTotallyReal d.K (hF.trans d.le)
  have sp : PolarisedDeformation.Spl d.K P := fun g hg => hD ⟨hg.1, Gal_anti kp hg.2⟩
  have := (PolarisedDeformation.ke.spl_iff d.K P hP).1 sp
  intro e
  exact this ((UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply (k := d.K) (d.placeUnder₈ P hP)).trans e)
end
section
variable {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {K : Fld} [NumberField K]

def th (ψ : Gal K →* ℂˣ) (g : G) : (Ol l)ˣ :=
  if h : g ∈ Gal K then Classical.epsilon fun u : (Ol l)ˣ => ((u : Ol l) : Ql l) = ι.symm ((ψ ⟨g, h⟩)⁻¹ : ℂˣ) else 1

end
variable {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {K : Fld} [NumberField K] {P : Ideal Zb}

end HilbertGaloisRepresentation.HilbertFormLemmas
end
end
section
open scoped NumberField Classical
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open LocalHarmonicAnalysis.LinkedSegments (cl supp dm)
open AutomorphicRepresentationsGL (Cusp Hecke)
open AutomorphicComparison (Rp GLv)
noncomputable section
namespace HilbertGaloisRepresentation.HilbertFormLemmas
section
theorem order_eq_of_norm_eq_zpow (x : WeilDeligneTheory.Pt) (u : x.Kˣ) (n : ℤ) (h : ‖(u : x.K)‖ = SymplecticTransfer.qv x.v ^ (-n)) : WeilDeligneTheory.E.F.od u = n := by
  have e := SymplecticTransfer.norm_of_val x.v (WeilDeligneTheory.E.F.valued_eq_exp_neg_ord₂ u)
  rw [h] at e
  have := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ x.v) (SymplecticTransfer.one_lt_residueCard₇ x.v).ne' e
  simpa using this.symm

theorem nu_unit (x : WeilDeligneTheory.Pt) (s : ℂ) (u : x.Kˣ) (h : ‖(u : x.K)‖ = 1) : BaseChangeAndInduction.nu x s u = 1 := by
  have := order_eq_of_norm_eq_zpow x u 0 (by simpa using h)
  exact Units.ext (by rw [PolarisedDeformation.kb.normPowerChar_apply_eq_cpow, this]; simp)

variable (d : HilbertGaloisRepresentation.A.CMQuaternionData)

end
end HilbertGaloisRepresentation.HilbertFormLemmas

end
end
