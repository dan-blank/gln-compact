import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part08
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part13
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part19
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.FreeBasis
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PrimitiveRootExponent
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SemilinearExtension
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.FiniteOrderCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.CharacterStabilizer
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.LargerConstantsAction.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.Main
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GraphsOfGroups.GroupAtPoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.LevelGenus
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.LevelActionKernel
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.QuotientTower
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.TwistedConstants
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.QuotientActionSubgroup
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenKernel
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.FieldOfDefinition
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.SmallLifts
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.PointOverLargerField
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.FixedBasis
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.FixedFieldGenerators
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.Directions
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.FreeActionCyclic
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.FrattiniSubgroup
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.LevelTowerFamily
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GraphsOfGroups.VertexGroupNormalizer
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GraphsOfGroups.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GraphsOfGroups.VertexGroups
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SenTheoryCharts (Qb)
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MarkedSurfaceGroups AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)

theorem isLocallyConstant_algEquiv_apply₆ {k L : Type} [Field k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L] (y : L) : IsLocallyConstant fun σ : L ≃ₐ[k] L => σ y := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun σ => ⟨(fun τ => σ⁻¹ * τ) ⁻¹' (k⟮y⟯.fixingSubgroup : Set (L ≃ₐ[k] L)), ?_, ?_, fun τ h => ?_⟩
  · have : FiniteDimensional k k⟮y⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
    exact (IntermediateField.fixingSubgroup_isOpen k⟮y⟯).preimage (continuous_const.mul continuous_id)
  · simp
  · have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h y (mem_adjoin_simple_self k y)
    have e : σ ((σ⁻¹ * τ) y) = τ y := by
      rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
    exact e.symm.trans (congrArg σ this)

section
variable {p : ℕ} [Fact p.Prime] {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group E] [TopologicalSpace E] (π : E →* (Ω ≃ₐ[K] Ω)) (ι : Ω →+* PadicAlgCl p)
def lfP : Subgroup (E × padicAbsGaloisGroup p) where
  carrier := PairsOverPlace π ι
  one_mem' := fun y => by simp
  mul_mem' {a b} h k := fun y => by
    show ι (π (a.1 * b.1) y) = (a.2 * b.2) (ι y)
    rw [map_mul, AlgEquiv.mul_apply, h, k, AlgEquiv.mul_apply]
  inv_mem' {a} h := fun y => a.2.injective (by
    show a.2 (ι (π a.1⁻¹ y)) = a.2 (a.2⁻¹ (ι y))
    rw [← h, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, mul_inv_cancel, map_one]; rfl)
theorem isClosed_pairsOverPlace [Algebra.IsAlgebraic K Ω] (c : Continuous π) : IsClosed (lfP π ι : Set (E × padicAbsGaloisGroup p)) := by
  have : (lfP π ι : Set (E × padicAbsGaloisGroup p)) = ⋂ y, {z | ι (π z.1 y) = z.2 (ι y)} := by ext z; simp [lfP, PairsOverPlace]
  rw [this]
  refine isClosed_iInter fun y => ?_
  have h := ((isLocallyConstant_algEquiv_apply₆ (k := K) y).comp_continuous (c.comp continuous_fst)).prodMk ((isLocallyConstant_algEquiv_apply₆ (k := ℚ_[p]) (ι y)).comp_continuous (continuous_snd (X := E)))
  exact isOpen_compl_iff.1 (h {w | ι w.1 = w.2}ᶜ)
omit [TopologicalSpace E] in
theorem isOpen_map_snd_pairsOverPlace [NumberField K] [IsAlgClosure K Ω] (s : Surjective π) : IsOpen ((lfP π ι).map (MonoidHom.snd E (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
  obtain ⟨b, hb⟩ := fg_top ℚ K
  let f : K →+* PadicAlgCl p := ι.comp (algebraMap K Ω)
  have : Finite (f '' b) := (b.finite_toSet.image f).to_subtype
  have : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (f '' b)) := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine Subgroup.isOpen_mono (H₁ := (adjoin ℚ_[p] (f '' b)).fixingSubgroup) (fun σ h => ?_) (IntermediateField.fixingSubgroup_isOpen _)
  obtain ⟨τ, hτ⟩ := AbsoluteGenusZero.f0_res (K := K) ι σ.toRingEquiv fun a => CurveTowers.em_eq (k := ℚ) ((σ.toRingEquiv : _ →+* _).comp f) f (fun c => by simp)
    (fun z hz => (IntermediateField.mem_fixingSubgroup_iff _ _).1 h _ (subset_adjoin _ _ ⟨z, hz, rfl⟩)) (hb.ge trivial : a ∈ _)
  obtain ⟨e, rfl⟩ := s τ
  exact ⟨(e, σ), hτ, rfl⟩
end
variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ} {K Ω P E : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  (X : CuspidalExtension.Mx (cy p K Ω) 0 (n + 3) P E)
theorem exists_mulAut_hom_of_conj_stable {D N A : Type} [Group D] [Group N] [Group A] (J : D →* A) (i : Injective J) (f : N →* A) (h : ∀ z d, ∃ d', J d' = f z * J d * (f z)⁻¹) :
    ∃ κ : N →* MulAut D, ∀ z d, J (κ z d) = f z * J d * (f z)⁻¹ := by
  choose F hF using h
  exact ⟨MonoidHom.mk' (fun z => ⟨⟨F z, F z⁻¹, fun d => i (by simp [hF, mul_assoc]), fun d => i (by simp [hF, mul_assoc])⟩, fun a b => i (by simp [hF, mul_assoc])⟩)
    fun a b => MulEquiv.ext fun d => i (by show J (F _ _) = J (F _ (F _ _)); simp [hF, mul_assoc]), hF⟩
end ProPGrothendieck.MotivicMarkedExtensions
