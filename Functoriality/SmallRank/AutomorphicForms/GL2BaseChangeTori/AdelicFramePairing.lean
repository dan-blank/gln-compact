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
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange BaseChangeAndInduction.QuadraticCharacterInduction
open AdelicSymplecticBasics (Pl Fv toV)
open WeilDeligneTheory.F (Ex)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
variable (b : Basis (Fin n) K L) (v : Pl K)
theorem lcm_ex (w : placesOver₃ L v) : Ex (algebraMap K L) (lcm w) := (exists_completion_hom_of_mem_plOv w.2).choose_spec
section fin
variable {v}
@[reducible] def lA (w : placesOver₃ L v) : Algebra (Fv K v) (Fv L w.1) := (lcm w).toAlgebra
attribute [local instance] lA
theorem moduleFinite_Fv_of_plOv (w : placesOver₃ L v) : Module.Finite (Fv K v) (Fv L w.1) := (lcm_ex v w).fin
attribute [local instance] moduleFinite_Fv_of_plOv
def gE {w : placesOver₃ L v} (h : Function.Surjective (lcm w)) : Fv K v ≃+* Fv L w.1 :=
  RingEquiv.ofBijective (lcm w) ⟨(lcm w).injective, h⟩
end fin
end CyclicBaseChange.E.TorusFrameConstruction
end
end
