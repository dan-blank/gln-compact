import Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.ArchimedeanEmbedding
import Functoriality.SmallRank.Adeles.ThetaSums.PoissonSummation
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.Statement
import Functoriality.SmallRank.LFunctions.UnitaryConverse.WhittakerLaws
import Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.GlobalStatement
section
open NumberField Module Filter Topology Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK trI χK_ap χK_rat χK_cont standardAdeleCharacter_nondegenerate finiteAdeleAddChar continuous_finiteAdeleCharacter)
open CyclicBaseChange.InfiniteEmbeddingTrace (ArchimedeanAlgebraMap norm_archimedeanMap)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (K L) in
def iA : AdeleRingProduct K →+* AdeleRingProduct L := (ArchimedeanAlgebraMap K L).prodMap (FiniteAdeleMap K L)
theorem iA_apply₂ (x : AdeleRingProduct K) : iA K L x = (ArchimedeanAlgebraMap K L x.1, FiniteAdeleMap K L x.2) := rfl
theorem adeleMap_algebraMap₄ (a : K) : iA K L (φK K a) = φK L (algebraMap K L a) := CyclicBaseChange.InfiniteEmbeddingTrace.adelicMap_algebraMap a
theorem continuous_adelic_frame_aux_map : Continuous (ArchimedeanAlgebraMap K L) := (AddMonoidHomClass.isometry_of_norm (ArchimedeanAlgebraMap K L) norm_archimedeanMap).continuous
theorem continuous_adeleMap₃ : Continuous (iA K L) := (continuous_adelic_frame_aux_map.comp continuous_fst).prodMk (continuous_finiteAdeleMap.comp continuous_snd)
theorem addChar_rat_infinite_mul_finite_eq_one {F : Type} [Field F] [NumberField F] (q : F) :
    ((Circle.exp (2 * Real.pi * trI (φK F q).1) : Circle) : ℂ) * (finiteAdeleAddChar (algebraMap F (FiniteAdeles₄ F) q) : Circle) = 1 := by
  have := χK_rat (F := F) q
  rwa [χK_ap] at this
theorem finiteAddChar_mul_eq_trace (z : L) (y : FiniteAdeles₄ K) : finiteAdeleAddChar (algebraMap L (FiniteAdeles₄ L) z * FiniteAdeleMap K L y) = finiteAdeleAddChar (algebraMap K (FiniteAdeles₄ K) (Algebra.trace K L z) * y) := by
  have c1 : Continuous fun y : FiniteAdeles₄ K => finiteAdeleAddChar (algebraMap L (FiniteAdeles₄ L) z * FiniteAdeleMap K L y) := continuous_finiteAdeleCharacter.comp (continuous_const.mul continuous_finiteAdeleMap)
  have c2 : Continuous fun y : FiniteAdeles₄ K => finiteAdeleAddChar (algebraMap K (FiniteAdeles₄ K) (Algebra.trace K L z) * y) := continuous_finiteAdeleCharacter.comp (continuous_const.mul continuous_id)
  refine strongApproximation_finiteAdeles.induction_on y (isClosed_eq c1 c2) fun a => ?_
  rw [Fm_algebraMap, ← map_mul, ← map_mul]
  have e1 := addChar_rat_infinite_mul_finite_eq_one (z * algebraMap K L a)
  have e2 := addChar_rat_infinite_mul_finite_eq_one (Algebra.trace K L z * a)
  rw [← tr_tower] at e1
  refine Circle.ext (mul_left_cancel₀ (Circle.coe_ne_zero _) (e1.trans e2.symm))
theorem adelicAddChar_mul_eq_trace (z : L) (x : AdeleRingProduct K) : χK L (φK L z * iA K L x) = χK K (φK K (Algebra.trace K L z) * x) := by
  rw [χK_ap, χK_ap, Prod.fst_mul, Prod.snd_mul, Prod.fst_mul, Prod.snd_mul, iA_apply₂]
  show _ * ((finiteAdeleAddChar (algebraMap L (FiniteAdeles₄ L) z * FiniteAdeleMap K L x.2) : Circle) : ℂ) = _ * ((finiteAdeleAddChar (algebraMap K (FiniteAdeles₄ K) _ * x.2) : Circle) : ℂ)
  rw [CyclicBaseChange.InfiniteEmbeddingTrace.tr_key, finiteAddChar_mul_eq_trace]
variable {n : ℕ}
def Rb (b : Fin n → L) : (Fin n → AdeleRingProduct K) →+ AdeleRingProduct L where
  toFun x := ∑ i, iA K L (x i) * φK L (b i)
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
theorem Rb_apply_eq_sum (b : Fin n → L) (x : Fin n → AdeleRingProduct K) : Rb b x = ∑ i, iA K L (x i) * φK L (b i) := rfl
theorem continuous_adelicFrameMap (b : Fin n → L) : Continuous (Rb (K := K) b) := by
  show Continuous fun x : Fin n → AdeleRingProduct K => ∑ i, iA K L (x i) * φK L (b i)
  exact continuous_finsetSum _ fun i _ => (continuous_adeleMap₃.comp (continuous_apply i)).mul continuous_const
def Dual (b c : Fin n → L) : Prop := ∀ i j, Algebra.trace K L (b i * c j) = if i = j then 1 else 0
theorem pair {b c : Fin n → L} (h : Dual (K := K) b c) (x y : Fin n → AdeleRingProduct K) : χK K (x ⬝ᵥ y) = χK L (Rb b x * Rb c y) := by
  have e : Rb b x * Rb c y = ∑ i, ∑ j, φK L (b i * c j) * iA K L (x i * y j) := by
    rw [Rb_apply_eq_sum, Rb_apply_eq_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul]; ring
  rw [e, ac_sum, dotProduct, ac_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ac_sum, Finset.prod_eq_single i (fun j _ hj => ?_) (by simp)]
  · rw [adelicAddChar_mul_eq_trace, h, if_pos rfl, map_one, one_mul]
  · rw [adelicAddChar_mul_eq_trace, h, if_neg hj.symm, map_zero, zero_mul, AddChar.map_zero_eq_one]
theorem adelicFrameMap_injective {b c : Fin n → L} (h : Dual (K := K) b c) : Function.Injective (Rb (K := K) b) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => funext fun i => standardAdeleCharacter_nondegenerate _ fun t => ?_
  have := pair h x (Pi.single i t)
  rw [hx, zero_mul, AddChar.map_zero_eq_one] at this
  rw [← this, dotProduct_single, mul_comm]
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector)
open CyclicBaseChange.InfiniteEmbeddingTrace (ArchimedeanAlgebraMap)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
def FiniteFrameMap (b : Fin n → L) : (Fin n → FiniteAdeles₄ K) →+ FiniteAdeles₄ L where
  toFun x := ∑ i, FiniteAdeleMap K L (x i) * algebraMap L (FiniteAdeles₄ L) (b i)
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
theorem finiteFrameMap_apply (b : Fin n → L) (x : Fin n → FiniteAdeles₄ K) : FiniteFrameMap b x = ∑ i, FiniteAdeleMap K L (x i) * algebraMap L (FiniteAdeles₄ L) (b i) := rfl
theorem continuous_finiteFrameMap (b : Fin n → L) : Continuous (FiniteFrameMap (K := K) b) := by
  show Continuous fun x : Fin n → FiniteAdeles₄ K => ∑ i, FiniteAdeleMap K L (x i) * algebraMap L (FiniteAdeles₄ L) (b i)
  exact continuous_finsetSum _ fun i _ => (continuous_finiteAdeleMap.comp (continuous_apply i)).mul continuous_const
theorem Rf_smul_eq_Fm_mul (b : Fin n → L) (c : FiniteAdeles₄ K) (x : Fin n → FiniteAdeles₄ K) : FiniteFrameMap b (c • x) = FiniteAdeleMap K L c * FiniteFrameMap b x := by
  simp [finiteFrameMap_apply, Finset.mul_sum, mul_assoc]
theorem Rf_algebraMap (b : Fin n → L) (ξ : Fin n → K) :
    FiniteFrameMap b (fun i => algebraMap K (FiniteAdeles₄ K) (ξ i)) = algebraMap L (FiniteAdeles₄ L) (∑ i, algebraMap K L (ξ i) * b i) := by
  simp [finiteFrameMap_apply, Fm_algebraMap]
def InfiniteFrameMap (b : Fin n → L) : (Fin n → ArchimedeanCompletionProduct K) →ₗ[ℝ] ArchimedeanCompletionProduct L where
  toFun x := ∑ i, ArchimedeanAlgebraMap K L (x i) * (φK L (b i)).1
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by simp [CyclicBaseChange.InfiniteEmbeddingTrace.archimedeanMap_smul, Finset.smul_sum]
theorem Rb_eq_Ri_Rf (b : Fin n → L) (x : AdelicRowVector K (Fin n)) : Rb b x = (InfiniteFrameMap b (RankinSelbergTheory.inf x), FiniteFrameMap b (RankinSelbergTheory.fin x)) := by
  rw [Rb_apply_eq_sum]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; rfl
  · rw [Prod.snd_sum]; rfl
theorem Rf_injective_of_dual {b c : Fin n → L} (h : Dual (K := K) b c) : Function.Injective (FiniteFrameMap (K := K) b) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have : Rb (K := K) b (fun i => (0, x i)) = 0 := by
    rw [Rb_eq_Ri_Rf, show FiniteFrameMap b (RankinSelbergTheory.fin fun i => ((0, x i) : AdeleRingProduct K)) = 0 from hx]
    refine Prod.ext ?_ rfl
    show InfiniteFrameMap b 0 = 0
    simp
  have := congrFun ((injective_iff_map_eq_zero _).1 (adelicFrameMap_injective h) _ this)
  exact funext fun i => congrArg Prod.snd (this i)
theorem Ri_injective_of_dual {b c : Fin n → L} (h : Dual (K := K) b c) : Function.Injective (InfiniteFrameMap (K := K) b) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have : Rb (K := K) b (fun i => (x i, 0)) = 0 := by
    rw [Rb_eq_Ri_Rf, show InfiniteFrameMap b (RankinSelbergTheory.inf fun i => ((x i, 0) : AdeleRingProduct K)) = 0 from hx]
    refine Prod.ext rfl ?_
    show FiniteFrameMap b 0 = 0
    simp
  have := congrFun ((injective_iff_map_eq_zero _).1 (adelicFrameMap_injective h) _ this)
  exact funext fun i => congrArg Prod.fst (this i)
def dualB (b : Basis (Fin n) K L) : Basis (Fin n) K L :=
  (Algebra.traceForm K L).dualBasis (traceForm_nondegenerate K L) b
theorem dual_l (b : Basis (Fin n) K L) : Dual (K := K) (dualB b) b := fun i j => by
  have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate K L) b i j
  simpa [dualB, Algebra.traceForm_apply, eq_comm] using this
theorem dual_r (b : Basis (Fin n) K L) : Dual (K := K) b (dualB b) := fun i j => by
  rw [mul_comm, dual_l b j i]; simp [eq_comm]
theorem finrank_mixedSpace_eq (F : Type) [Field F] [NumberField F] : finrank ℝ (ArchimedeanCompletionProduct F) = finrank ℚ F := mixedEmbedding.finrank F
theorem n_eq (b : Basis (Fin n) K L) : finrank K L = n := by simpa using finrank_eq_card_basis b
def InfiniteFrameEquiv (b : Basis (Fin n) K L) : (Fin n → ArchimedeanCompletionProduct K) ≃L[ℝ] ArchimedeanCompletionProduct L :=
  (LinearMap.linearEquivOfInjective (InfiniteFrameMap b) (Ri_injective_of_dual (dual_r b)) (by
    rw [finrank_pi_fintype]
    simp only [finrank_mixedSpace_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← finrank_mul_finrank ℚ K L, n_eq b, mul_comm])).toContinuousLinearEquiv
theorem int_mult (b : Basis (Fin n) K L) : ∃ N : ℤ, N ≠ 0 ∧ ∀ (a : 𝓞 L) i, IsIntegral ℤ ((N : K) * b.repr (a : L) i) := by
  classical
  let B := RingOfIntegers.basis L
  obtain ⟨y, hy, h⟩ := exists_integral_multiples ℤ ℚ (L := K) (Finset.univ.image fun p : _ × Fin n => b.repr (B p.1 : L) p.2)
  refine ⟨y, hy, fun a i => ?_⟩
  have e : (a : L) = ∑ e, (B.repr a e) • (B e : L) := by
    conv_lhs => rw [← B.sum_repr a]
    simp
  rw [e, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun j _ => ?_
  have := h _ (Finset.mem_image.2 ⟨(j, i), Finset.mem_univ _, rfl⟩)
  have e2 : (y : K) * b.repr (B.repr a j • (B j : L)) i = (B.repr a j : K) * (y • b.repr (B j : L) i) := by
    rw [← Int.cast_smul_eq_zsmul K (B.repr a j), map_smul, Finsupp.smul_apply, smul_eq_mul, zsmul_eq_mul, mul_left_comm]
  rw [e2]
  exact (isIntegral_algebraMap (R := ℤ) (x := B.repr a j)).mul this
theorem algebraMap_mem_Ohat_of_isIntegral {a : K} (h : IsIntegral ℤ a) : algebraMap K (FiniteAdeles₄ K) a ∈ IntegralFiniteAdeles₃ K := mem_integralFiniteAdeles.2 fun v => by
  rw [ev_alg]
  exact WeilDeligneTheory.F.nle.2 (WeilDeligneTheory.F.int_le (h.algebraMap (A := K) (B := Fv K v)))
theorem isIntegral_of_algebraMap_mem_Ohat {a : L} (h : algebraMap L (FiniteAdeles₄ L) a ∈ IntegralFiniteAdeles₃ L) : IsIntegral ℤ a := by
  obtain ⟨x, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one L a fun v => by
    rw [← WeilDeligneTheory.F.val_alg]
    exact WeilDeligneTheory.F.nle.1 (mem_integralFiniteAdeles.1 h v)
  exact x.isIntegral_coe
theorem Ohat_subset_closure_inter_range : (IntegralFiniteAdeles₃ L : Set (FiniteAdeles₄ L)) ⊆ closure (IntegralFiniteAdeles₃ L ∩ range (algebraMap L (FiniteAdeles₄ L))) :=
  strongApproximation_finiteAdeles.open_subset_closure_inter isOpen_integralFiniteAdeles₄
def Lam (b : Fin n → L) : Set (FiniteAdeles₄ L) := FiniteFrameMap (K := K) b '' univ.pi fun _ => (IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K))
theorem Lam_cpt (b : Fin n → L) : IsCompact (Lam (K := K) b) :=
  (isCompact_univ_pi fun _ => isCompact_integralFiniteAdeles₄).image (continuous_finiteFrameMap b)
theorem sum_repr (b : Basis (Fin n) K L) (a : L) : ∑ i, algebraMap K L (b.repr a i) * b i = a := by
  conv_rhs => rw [← b.sum_repr a]
  simp [Algebra.smul_def]
theorem N_Lam (b : Basis (Fin n) K L) {N : ℤ} (hN : ∀ (a : 𝓞 L) i, IsIntegral ℤ ((N : K) * b.repr (a : L) i)) {y : FiniteAdeles₄ L}
    (hy : y ∈ IntegralFiniteAdeles₃ L) : algebraMap L (FiniteAdeles₄ L) N * y ∈ Lam (K := K) b := by
  have hc : IsClosed (Lam (K := K) b) := (Lam_cpt _).isClosed
  have := map_mem_closure (f := fun y => algebraMap L (FiniteAdeles₄ L) N * y) (t := Lam (K := K) b) (continuous_const.mul continuous_id) (Ohat_subset_closure_inter_range hy) ?_
  · rwa [hc.closure_eq] at this
  rintro z ⟨hz, a, rfl⟩
  have ha := isIntegral_of_algebraMap_mem_Ohat hz
  refine ⟨fun i => algebraMap K (FiniteAdeles₄ K) ((N : K) * b.repr a i), fun i _ => algebraMap_mem_Ohat_of_isIntegral (hN ⟨a, ha⟩ i), ?_⟩
  rw [Rf_algebraMap]
  show _ = algebraMap L (FiniteAdeles₄ L) N * algebraMap L (FiniteAdeles₄ L) a
  rw [← map_mul]
  congr 1
  simp only [map_mul, map_intCast, mul_assoc, ← Finset.mul_sum, sum_repr]
theorem Rf_surjective (b : Basis (Fin n) K L) : Function.Surjective (FiniteFrameMap (K := K) b) := fun y => by
  obtain ⟨N, h0, hN⟩ := int_mult b
  obtain ⟨a, ha⟩ := strongApproximation_finiteAdeles.exists_mem_open (s := {z | y - z ∈ IntegralFiniteAdeles₃ L})
    (isOpen_integralFiniteAdeles₄.preimage (continuous_const.sub continuous_id)) ⟨y, by simp [zero_mem]⟩
  obtain ⟨x, hx, e⟩ := N_Lam b hN ha
  have hK : (N : K) ≠ 0 := by exact_mod_cast h0
  have hL : (N : L) ≠ 0 := by exact_mod_cast h0
  have i1 : algebraMap L (FiniteAdeles₄ L) (algebraMap K L (N : K)⁻¹) * algebraMap L (FiniteAdeles₄ L) (N : L) = 1 := by
    rw [← map_mul, map_inv₀, map_intCast, inv_mul_cancel₀ hL, map_one]
  refine ⟨algebraMap K (FiniteAdeles₄ K) (N : K)⁻¹ • x + fun i => algebraMap K (FiniteAdeles₄ K) (b.repr a i), ?_⟩
  rw [map_add, Rf_smul_eq_Fm_mul, Rf_algebraMap, sum_repr, e, Fm_algebraMap, ← mul_assoc]
  rw [i1, one_mul, sub_add_cancel]
def RfQ (b : Basis (Fin n) K L) : (Fin n → FiniteAdeles₄ K) ≃+ FiniteAdeles₄ L :=
  AddEquiv.ofBijective (FiniteFrameMap b) ⟨Rf_injective_of_dual (dual_r b), Rf_surjective b⟩
theorem continuous_finiteFrameEquiv_symm (b : Basis (Fin n) K L) : Continuous (RfQ b).symm := by
  refine continuous_of_continuousAt_zero (RfQ b).symm.toAddMonoidHom ?_
  obtain ⟨N, h0, hN⟩ := int_mult b
  let C : Set (Fin n → FiniteAdeles₄ K) := univ.pi fun _ => (IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K))
  have : CompactSpace C := isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => isCompact_integralFiniteAdeles₄)
  let f : C → FiniteAdeles₄ L := fun x => FiniteFrameMap b x.1
  have hf : IsClosedEmbedding f := Continuous.isClosedEmbedding ((continuous_finiteFrameMap b).comp continuous_subtype_val)
    fun x y e => Subtype.ext (Rf_injective_of_dual (dual_r b) e)
  have hL : (N : L) ≠ 0 := by exact_mod_cast h0
  have hW : range f ∈ 𝓝 (0 : FiniteAdeles₄ L) := by
    refine Filter.mem_of_superset ((isOpen_integralFiniteAdeles₄.preimage (continuous_const.mul continuous_id :
      Continuous fun y : FiniteAdeles₄ L => algebraMap L (FiniteAdeles₄ L) (N : L)⁻¹ * y)).mem_nhds (by simp [zero_mem])) fun y hy => ?_
    obtain ⟨x, hx, e⟩ := N_Lam b hN (show algebraMap L (FiniteAdeles₄ L) (N : L)⁻¹ * y ∈ IntegralFiniteAdeles₃ L from hy)
    refine ⟨⟨x, hx⟩, e.trans ?_⟩
    rw [← mul_assoc]
    have : algebraMap L (FiniteAdeles₄ L) (N : L) * algebraMap L (FiniteAdeles₄ L) (N : L)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hL, map_one]
    rw [this, one_mul]
  refine ContinuousOn.continuousAt ?_ hW
  rw [continuousOn_iff_continuous_domRestrict]
  let e := hf.isEmbedding.toHomeomorph
  have : (range f).domRestrict (RfQ b).symm.toAddMonoidHom = Subtype.val ∘ e.symm := funext fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Function.comp, Homeomorph.symm_apply_apply]
    exact (RfQ b).symm_apply_apply x.1
  rw [this]
  exact continuous_subtype_val.comp e.symm.continuous
def AdelicFrameEquiv (b : Basis (Fin n) K L) : AdelicRowVector K (Fin n) ≃ₜ+ AdeleRingProduct L where
  toFun := Rb b
  invFun y i := ((InfiniteFrameEquiv b).symm y.1 i, (RfQ b).symm y.2 i)
  left_inv x := adelicFrameMap_injective (dual_r b) (by
    rw [Rb_eq_Ri_Rf, Rb_eq_Ri_Rf]
    exact Prod.ext (by
      show InfiniteFrameMap b ((InfiniteFrameEquiv b).symm (InfiniteFrameMap b (RankinSelbergTheory.inf x), _).1) = _
      exact (InfiniteFrameEquiv b).apply_symm_apply _) ((RfQ b).apply_symm_apply _))
  right_inv y := by
    rw [Rb_eq_Ri_Rf]
    exact Prod.ext ((InfiniteFrameEquiv b).apply_symm_apply _) ((RfQ b).apply_symm_apply _)
  map_add' := map_add _
  continuous_toFun := continuous_adelicFrameMap b
  continuous_invFun := continuous_pi fun i => ((continuous_apply i).comp ((InfiniteFrameEquiv b).symm.continuous.comp continuous_fst)).prodMk
    ((continuous_apply i).comp ((continuous_finiteFrameEquiv_symm b).comp continuous_snd))
theorem adelicFrameEquiv_apply (b : Basis (Fin n) K L) (x) : AdelicFrameEquiv b x = Rb b x := rfl
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector rv μV μR μF AdelicVectorFundamentalDomain AdeleFundamentalDomain existsUnique_add_mem_DV existsUnique_add_mem_DA measurableSet_DV measure_DV_eq_one)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
@[reducible] def la : AddAction L (AdeleRingProduct L) where
  vadd q x := φK L q + x
  zero_vadd x := by show φK L 0 + x = x; rw [map_zero, zero_add]
  add_vadd a b x := by show φK L (a + b) + x = φK L a + (φK L b + x); rw [map_add, add_assoc]
attribute [local instance] la
local instance : MeasurableConstVAdd L (AdeleRingProduct L) := ⟨fun ξ => measurable_const_add (φK L ξ)⟩
local instance (μ : Measure (AdeleRingProduct L)) [μ.IsAddLeftInvariant] : VAddInvariantMeasure L (AdeleRingProduct L) μ :=
  ⟨fun ξ s _ => measure_preimage_add μ (φK L ξ) s⟩
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK standardAdeleCharacter_nondegenerate)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector rv)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
variable (b : Basis (Fin n) K L)
def RowMultiplicationMatrix : L →* Matrix (Fin n) (Fin n) K where
  toFun a := (Algebra.leftMulMatrix b a)ᵀ
  map_one' := by simp
  map_mul' x y := by rw [mul_comm x y, map_mul, transpose_mul]
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange BaseChangeAndInduction.QuadraticCharacterInduction
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector inf fin)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
theorem ev_Fm_upd_of_not_mem_plOv {v : Pl K} {w : Pl L} (h : w ∉ placesOver₃ L v) (x) : ev w (FiniteAdeleMap K L (upd v 0 x)) = 0 := by
  have n : w.under (𝓞 K) ≠ v := fun e => h (mem_placesOver_iff₃.2 (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal e))
  rw [ev_finiteAdeleMap, ev_update_ne n, map_zero, map_zero]
theorem eval_finiteFrameMap (b : Fin n → L) {v : Pl K} (w : placesOver₃ L v) (x : Fin n → FiniteAdeles₄ K) :
    ev w.1 (FiniteFrameMap b x) = ∑ i, lcm w (ev v (x i)) * toV w.1 (b i) := by
  rw [finiteFrameMap_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ev_Fm_eq_lcm_ev v w, ev_alg]
theorem Rf_upd_smul_eq_zero (b : Fin n → L) (v : Pl K) (x : Fin n → FiniteAdeles₄ K) (hz : ∀ w ∈ placesOver₃ L v, ev w (FiniteFrameMap b x) = 0) :
    FiniteFrameMap b (upd v 0 1 • x) = 0 := by
  rw [Rf_smul_eq_Fm_mul]
  refine ext_ev fun w => ?_
  by_cases h : w ∈ placesOver₃ L v
  · rw [map_mul, hz w h, mul_zero, map_zero]
  · rw [map_mul, ev_Fm_upd_of_not_mem_plOv h, zero_mul, map_zero]
theorem eval_eq_iff_eval_finiteFrameMap_eq (b : Basis (Fin n) K L) (v : Pl K) (x y : Fin n → FiniteAdeles₄ K) :
    (∀ i, ev v (x i) = ev v (y i)) ↔ ∀ w ∈ placesOver₃ L v, ev w (FiniteFrameMap b x) = ev w (FiniteFrameMap b y) := by
  refine ⟨fun h w hw => ?_, fun h i => ?_⟩
  · rw [eval_finiteFrameMap b ⟨w, hw⟩, eval_finiteFrameMap b ⟨w, hw⟩]
    simp only [h]
  · have hz : ∀ w ∈ placesOver₃ L v, ev w (FiniteFrameMap b (x - y)) = 0 := fun w hw => by rw [map_sub, map_sub, h w hw, sub_self]
    have := congrFun ((injective_iff_map_eq_zero _).1 (Rf_injective_of_dual (dual_r b)) _ (Rf_upd_smul_eq_zero b v _ hz)) i
    have e := congrArg (ev v) this
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul, ev_update_self, one_mul, map_sub, Pi.zero_apply, map_zero] at e
    exact sub_eq_zero.1 e
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange BaseChangeAndInduction.QuadraticCharacterInduction
open AdelicSymplecticBasics (Pl Fv toV)
open WeilDeligneTheory.F (Ex)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
variable (b : Basis (Fin n) K L) (v : Pl K)
theorem lcm_ex (w : placesOver₃ L v) : Ex (algebraMap K L) (lcm w) := (exists_completion_hom_of_mem_plOv w.2).choose_spec
theorem lcm_alg (w : placesOver₃ L v) (a : K) : lcm w (toV v a) = toV w.1 (algebraMap K L a) := (lcm_ex v w).2 a
def LocalFrameMap (x : Fin n → Fv K v) (w : placesOver₃ L v) : Fv L w.1 := ∑ i, lcm w (x i) * toV w.1 (b i)
theorem Ly_injective : Function.Injective (LocalFrameMap b v) := fun x y e => by
  have h := (eval_eq_iff_eval_finiteFrameMap_eq b v (fun i => upd v 0 (x i)) (fun i => upd v 0 (y i))).2 fun w hw => by
    rw [eval_finiteFrameMap b ⟨w, hw⟩, eval_finiteFrameMap b ⟨w, hw⟩]
    simp only [ev_update_self]
    exact congrFun e ⟨w, hw⟩
  exact funext fun i => by simpa [ev_update_self] using h i
theorem Ly_surjective : Function.Surjective (LocalFrameMap b v) := fun x => by
  classical
  let Y : FiniteAdeles₄ L := ∑ w : placesOver₃ L v, upd w.1 0 (x w)
  refine ⟨fun i => ev v ((RfQ b).symm Y i), funext fun w => ?_⟩
  have : ev w.1 (FiniteFrameMap b ((RfQ b).symm Y)) = x w := by
    have e : FiniteFrameMap b ((RfQ b).symm Y) = Y := (RfQ b).apply_symm_apply Y
    rw [e, map_sum, Finset.sum_eq_single w (fun u _ h => by
      rw [ev_update_ne (fun e => h (Subtype.ext e.symm)), map_zero]) (by simp), ev_update_self]
  rw [← this, eval_finiteFrameMap b w]; rfl
section fin
variable {v}
def IsCompletelySplitAt (L : Type) [Field L] [NumberField L] [Algebra K L] (v : Pl K) : Prop := ∀ w : placesOver₃ L v, Function.Surjective (lcm w)
@[reducible] def lA (w : placesOver₃ L v) : Algebra (Fv K v) (Fv L w.1) := (lcm w).toAlgebra
attribute [local instance] lA
theorem moduleFinite_Fv_of_plOv (w : placesOver₃ L v) : Module.Finite (Fv K v) (Fv L w.1) := (lcm_ex v w).fin
attribute [local instance] moduleFinite_Fv_of_plOv
variable (v) in
def LyE : (Fin n → Fv K v) ≃ₗ[Fv K v] (∀ w : placesOver₃ L v, Fv L w.1) := LinearEquiv.ofBijective
  { toFun := LocalFrameMap b v
    map_add' := fun x y => funext fun w => by simp [LocalFrameMap, add_mul, Finset.sum_add_distrib]
    map_smul' := fun c x => funext fun w => by
      show ∑ i, lcm w (c * x i) * _ = lcm w c * ∑ i, lcm w (x i) * _
      simp [Finset.mul_sum, mul_assoc] } ⟨Ly_injective b v, Ly_surjective b v⟩
variable (v) in
include b in
theorem sum_d : ∑ w : placesOver₃ L v, finrank (Fv K v) (Fv L w.1) = n := by
  have h1 := (LyE b v).finrank_eq
  rw [finrank_fin_fun, finrank_pi_fintype] at h1
  exact h1.symm
theorem d_one {w : placesOver₃ L v} : finrank (Fv K v) (Fv L w.1) = 1 ↔ Function.Surjective (lcm w) := by
  rw [finrank_eq_one_iff_of_nonzero' (1 : Fv L w.1) one_ne_zero]
  refine ⟨fun h z => ?_, fun h z => ?_⟩
  · obtain ⟨c, hc⟩ := h z
    exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]; rfl⟩
  · obtain ⟨c, hc⟩ := h z
    exact ⟨c, by rw [Algebra.smul_def, mul_one]; exact hc⟩
variable (v) in
include b in
theorem split_iff_card_placesOver_eq : IsCompletelySplitAt L v ↔ (placesOver₃ L v).card = n := by
  have hs := sum_d (L := L) b v
  have hp : ∀ w : placesOver₃ L v, 1 ≤ finrank (Fv K v) (Fv L w.1) := fun w => finrank_pos
  constructor
  · intro h
    rw [← hs, Finset.sum_congr rfl fun w _ => d_one.2 (h w)]
    simp
  · intro h w
    refine d_one.1 ?_
    have e : ∑ w : placesOver₃ L v, 1 = ∑ w : placesOver₃ L v, finrank (Fv K v) (Fv L w.1) := by rw [hs]; simp [h]
    exact ((Finset.sum_eq_sum_iff_of_le fun w _ => hp w).1 e w (Finset.mem_univ _)).symm
def gE {w : placesOver₃ L v} (h : Function.Surjective (lcm w)) : Fv K v ≃+* Fv L w.1 :=
  RingEquiv.ofBijective (lcm w) ⟨(lcm w).injective, h⟩
theorem gE_ap {w : placesOver₃ L v} (h : Function.Surjective (lcm w)) (x) : gE h x = lcm w x := rfl
theorem localNorm_eq_of_surjective {w : placesOver₃ L v} (h : Function.Surjective (lcm w)) (z : Fv L w.1) : nmL v w.1 z = (gE h).symm z := by
  obtain ⟨a, rfl⟩ := h z
  rw [localNorm_eq (lcm_ex v w), ← gE_ap h, RingEquiv.symm_apply_apply, gE_ap]
  show Algebra.norm (Fv K v) (algebraMap (Fv K v) (Fv L w.1) a) = a
  rw [Algebra.norm_algebraMap, d_one.2 h, pow_one]
end fin
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set IntermediateField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG adelicEmbedding_rational_eq_map continuous_vG ideleToAdele injective_vI)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector rv G)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
theorem fin_KL : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
variable (b : Basis (Fin n) K L)
variable {θ : L} {γ : CyclicBaseChange.E.SquareMatrix₅ K n} (hγ : RowMultiplicationMatrix b θ = γ) (hθ : Algebra.adjoin K {θ} = ⊤)
include hγ hθ
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange BaseChangeAndInduction.QuadraticCharacterInduction
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG ideleToAdele)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector rv)
variable {k L : Fld} [NumberField k] [NumberField L] (h : k ≤ L)
theorem fin_rel : (letI := (incl h).toAlgebra; finrank k L) = k.relfinrank L :=
  (BaseChangeAndInduction.Q.finrank_eq h).trans (CharactersWithLocalConditions.relfinrank_eq h).1.symm
theorem split_card (v : AutomorphicTensorProduct.Pl k) : SplitIn h v ↔ (ov h v).card = k.relfinrank L := by
  have : {w | und h w = v} = (↑(ov h v) : Set (AutomorphicTensorProduct.Pl L)) := by ext w; simp [AutomorphicTensorProduct.mem_placesOver₅]
  rw [SplitIn, this, Set.ncard_coe_finset]
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange BaseChangeAndInduction.QuadraticCharacterInduction
open AdelicSymplecticBasics (Fv toV)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
theorem gen_of_inj {v : AdelicSymplecticBasics.Pl K} (hs : IsCompletelySplitAt L v) (e : Fin n ≃ placesOver₃ L v) (hfin : finrank K L = n) {θ : L}
    (hl : Function.Injective fun i => nmL v (e i).1 (toV (e i).1 θ)) : (minpoly K θ).natDegree = n := by
  have := fin_KL (K := K) (L := L)
  have hint : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  refine le_antisymm (hfin ▸ minpoly.natDegree_le θ) ?_
  set g := (minpoly K θ).map (algebraMap K (Fv K v))
  have hg : g ≠ 0 := ((minpoly.monic hint).map _).ne_zero
  have hr : ∀ i, nmL v (e i).1 (toV (e i).1 θ) ∈ g.roots.toFinset := fun i => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot.def, Polynomial.eval_map]
    let ψ : L →+* Fv K v := ((gE (hs (e i))).symm : Fv L (e i).1 →+* Fv K v).comp (algebraMap L (Fv L (e i).1))
    have hψ : ψ.comp (algebraMap K L) = algebraMap K (Fv K v) := RingHom.ext fun a => by
      show (gE (hs (e i))).symm (toV (e i).1 (algebraMap K L a)) = _
      rw [← lcm_alg, ← gE_ap (hs (e i)), RingEquiv.symm_apply_apply]
      rfl
    have := congrArg ψ (minpoly.aeval K θ)
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hψ, map_zero] at this
    rw [localNorm_eq_of_surjective (hs (e i))]
    exact this
  have h1 : (Finset.univ.image fun i => nmL v (e i).1 (toV (e i).1 θ)).card = n := by
    rw [Finset.card_image_of_injective _ hl]; simp
  calc n = _ := h1.symm
    _ ≤ g.roots.toFinset.card := Finset.card_le_card (Finset.image_subset_iff.2 fun i _ => hr i)
    _ ≤ g.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := Polynomial.card_roots' _
    _ ≤ _ := Polynomial.natDegree_map_le
theorem char_min (b : Basis (Fin n) K L) {θ : L} (hd : (minpoly K θ).natDegree = n) : (RowMultiplicationMatrix b θ).charpoly = minpoly K θ := by
  have := fin_KL (K := K) (L := L)
  have hint : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  set M := Algebra.leftMulMatrix b θ
  have e0 : (RowMultiplicationMatrix b θ).charpoly = M.charpoly := charpoly_transpose M
  rw [e0]
  have h0 : Polynomial.aeval θ M.charpoly = 0 := by
    refine Algebra.leftMulMatrix_injective b ?_
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact aeval_self_charpoly M
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (charpoly_monic M) (minpoly.dvd K θ h0) ?_
  rw [charpoly_natDegree_eq_dim, hd, Fintype.card_fin]
end CyclicBaseChange.E.TorusFrameConstruction
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL CMBaseChange BaseChangeAndInduction.QuadraticCharacterInduction CyclicBaseChange.E.TorusFrameConstruction
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
theorem TorusFrameConstruction.theta0 : Theta := fun k L _ _ h n hn hpos => by
  let _ := (incl h).toAlgebra
  have hfin : finrank k L = n := (fin_rel h).trans hn
  refine ⟨fun B N => ?_, fun v hv => ?_, fun S e O hS hO => ?_⟩
  · have hT : {v : AutomorphicTensorProduct.Pl k | SymplecticTransfer.qv v ≤ N}.Finite := by
      refine ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 k) ⌊N⌋₊).preimage (f := IsDedekindDomain.HeightOneSpectrum.asIdeal)
        fun _ _ _ _ e => IsDedekindDomain.HeightOneSpectrum.ext e).subset fun v hv => ?_
      exact Nat.le_floor hv
    obtain ⟨v, hv, hn'⟩ := ((BaseChangeAndInduction.splInf_le h).sdiff (B.finite_toSet.union hT)).nonempty
    exact ⟨v, fun m => hn' (.inl m), hv, not_le.1 fun m => hn' (.inr m)⟩
  · exact ⟨(Finset.equivFinOfCardEq (((split_card h v).1 hv).trans hn)).symm⟩
  have := fin_KL (K := k) (L := L)
  let b : Basis (Fin n) k L := Module.finBasisOfFinrankEq k L hfin
  have hs : ∀ v : S, IsCompletelySplitAt L v.1 := fun v => (split_iff_card_placesOver_eq b v.1).2 (((split_card h v.1).1 (hO v.1 v.2).1).trans hn)
  have hm : ∀ (v : S) i, (e v i).1 ∈ CyclicBaseChange.E.ovS h S := fun v i => Finset.mem_biUnion.2 ⟨v.1, v.2, (e v i).2⟩
  let F : UnitaryConverseTheorem.RS (CyclicBaseChange.E.ovS h S) → ∀ v : S, Fin n → Fv k v.1 := fun y v i => nmL v.1 (e v i).1 (y.2 ⟨(e v i).1, hm v i⟩)
  let U : Set (UnitaryConverseTheorem.RS (CyclicBaseChange.E.ovS h S)) := {y | ∀ v : S, F y v ∈ O v.1}
  have hUo : IsOpen U := by
    have : U = ⋂ v : S, (fun y => F y v) ⁻¹' O v.1 := by ext y; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun v => ?_
    have hc : Continuous fun y : UnitaryConverseTheorem.RS (CyclicBaseChange.E.ovS h S) => F y v := continuous_pi fun i =>
      (continuous_localNorm (e v i).2).comp ((continuous_apply (⟨(e v i).1, hm v i⟩ : ↥(CyclicBaseChange.E.ovS h S))).comp continuous_snd)
    exact (hO v.1 v.2).2.1.preimage hc
  choose l hl using fun v : S => (hO v.1 v.2).2.2.1
  have hUn : U.Nonempty := by
    let Y : FiniteAdeles₄ L := ∑ v : S, ∑ i, upd (e v i).1 0 (lcm (e v i) (l v i))
    refine ⟨UnitaryConverseTheorem.ρS _ (0, Y), fun v => ?_⟩
    have hY : ∀ i, ev (e v i).1 Y = lcm (e v i) (l v i) := fun i => by
      rw [map_sum, Finset.sum_eq_single v (fun v' _ hv' => ?_) (by simp), map_sum, Finset.sum_eq_single i (fun i' _ hi' => ?_) (by simp), ev_update_self]
      · rw [ev_update_ne (fun c => hi' ((e v).injective (Subtype.ext c.symm))), map_zero]
      · rw [map_sum]
        refine Finset.sum_eq_zero fun i' _ => ?_
        rw [ev_update_ne, map_zero]
        intro c
        exact hv' (Subtype.ext (((under_of (e v' i').2).symm.trans (by rw [c])).trans (under_of (e v i).2)))
    have : F (UnitaryConverseTheorem.ρS _ (0, Y)) v = l v := funext fun i => by
      show nmL v.1 (e v i).1 (ev (e v i).1 Y) = _
      rw [hY, localNorm_eq_of_surjective (hs v (e v i)), ← gE_ap (hs v (e v i)), RingEquiv.symm_apply_apply]
    rw [this]
    exact hl v
  obtain ⟨θ₁, h₁⟩ := UnitaryConverseTheorem.dense_R.exists_mem_open hUo hUn
  have hθ : ∃ θ : L, θ ≠ 0 ∧ UnitaryConverseTheorem.ρS (CyclicBaseChange.E.ovS h S) (φK L θ) ∈ U := by
    by_cases c : θ₁ = 0
    · obtain ⟨a, a0, ha⟩ := UnitaryConverseTheorem.exists_small (K := L) (CyclicBaseChange.E.ovS h S)
      have h0 : (0 : UnitaryConverseTheorem.RS (CyclicBaseChange.E.ovS h S)) ∈ U := by
        have := h₁
        rwa [c, map_zero, map_zero] at this
      obtain ⟨m, hm'⟩ := (ha.eventually (hUo.mem_nhds h0)).exists
      exact ⟨a m, a0 m, hm'⟩
    · exact ⟨θ₁, c, h₁⟩
  obtain ⟨θ, t0, hU⟩ := hθ
  obtain ⟨v₀, hv₀⟩ := hS
  have hint : IsIntegral k θ := Algebra.IsIntegral.isIntegral θ
  have hd : (minpoly k θ).natDegree = n :=
    gen_of_inj (hs ⟨v₀, hv₀⟩) (e ⟨v₀, hv₀⟩) hfin ((hO v₀ hv₀).2.2.2 _ (hU ⟨v₀, hv₀⟩))
  refine ⟨Units.mk0 θ t0, RowMultiplicationMatrix b θ, ?_, ?_, ?_, fun v => hU v⟩
  · rw [char_min b hd]; exact minpoly.irreducible hint
  · rw [char_min b hd]; exact minpoly.aeval k θ
  · exact (isUnit_det_of_right_inverse (B := RowMultiplicationMatrix b θ⁻¹) (by rw [← map_mul, mul_inv_cancel₀ t0, map_one])).ne_zero
end CyclicBaseChange.E
end
end
section
namespace CyclicBaseChange.E
theorem theta (I : AutomorphicTensorProduct.In) : Theta := TorusFrameConstruction.theta0
end CyclicBaseChange.E
end
