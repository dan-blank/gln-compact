import Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.WhittakerHeredity
import Functoriality.SmallRank.PadicGroups.UnitaryGeneric.RankinSelbergHolomorphy
import Functoriality.SmallRank.LFunctions.LandauLemma.ConjugateParameter
import Mathlib.Analysis.Matrix.Order
import Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.CyclicCompletions
import Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.IteratedInduction
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal ComplexOrder
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open LocalHarmonicAnalysis.GelfandKazhdan (IsPositiveSemidefiniteForm)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {β : Blocks n}
theorem sesqForm_sum_smul_eq_dotProduct_gram_mulVec {V I : Type} [AddCommGroup V] [Module ℂ V] [Fintype I] {b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (x : I → V) (c : I → ℂ) :
    b (∑ s, c s • x s) (∑ s, c s • x s) = star c ⬝ᵥ ((of fun s t => b (x s) (x t)) *ᵥ c) := by
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, dotProduct, mulVec, Finset.mul_sum,
    smul_eq_mul, of_apply, RingHom.id_apply, Pi.star_apply, Complex.star_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem PositiveSemidefinite₂.nn {V : Type} [AddCommGroup V] [Module ℂ V] {b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (h : IsPositiveSemidefiniteForm b) (x) : 0 ≤ b x x :=
  Complex.nonneg_iff.2 ⟨h.pos x, (Complex.conj_eq_iff_im.1 (h.symm x x).symm).symm⟩
theorem exists_psd_form_tprod {I : Type} [Fintype I] {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    (b : ∀ i, Y i →ₗ⋆[ℂ] Y i →ₗ[ℂ] ℂ) (h : ∀ i, IsPositiveSemidefiniteForm (b i)) : ∃ B : (⨂[ℂ] i, Y i) →ₗ⋆[ℂ] (⨂[ℂ] i, Y i) →ₗ[ℂ] ℂ,
      IsPositiveSemidefiniteForm B ∧ ∀ x y, B (tprod ℂ x) (tprod ℂ y) = ∏ i, b i (x i) (y i) := by
  classical
  let m := ((dualDistrib (R := ℂ) (M := Y)).compMultilinearMap (tprod ℂ))
  let M : MultilinearMap ℂ Y (AutomorphicRepresentationsGL.Ex.ConjugateModule (Module.Dual ℂ (⨂[ℂ] i, Y i))) :=
    { toFun := fun x => AutomorphicRepresentationsGL.Ex.toC _ (m fun i => b i (x i))
      map_update_add' := fun x i y z => by
        simp only [Function.apply_update (fun i => b i), map_add, MultilinearMap.map_update_add]
      map_update_smul' := fun x i c y => by
        simp only [Function.apply_update (fun i => b i), map_smulₛₗ, MultilinearMap.map_update_smul]
        simp }
  let B : (⨂[ℂ] i, Y i) →ₗ⋆[ℂ] (⨂[ℂ] i, Y i) →ₗ[ℂ] ℂ := (AutomorphicRepresentationsGL.Ex.ofC _).comp (lift M)
  have e (x y) : B (tprod ℂ x) (tprod ℂ y) = ∏ i, b i (x i) (y i) := by
    simp only [B, LinearMap.comp_apply, lift.tprod]
    exact dualDistrib_apply _ _
  refine ⟨B, ⟨fun x y => ?_, fun y => ?_⟩, e⟩
  · induction x using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | smul_tprod c x =>
      induction y using PiTensorProduct.induction_on with
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | smul_tprod c' x' =>
        simp only [map_smulₛₗ, LinearMap.smul_apply, e, fun i => (h i).symm (x i) (x' i)]; simp [mul_left_comm]
  obtain ⟨N, c, x, rfl⟩ := Submodule.mem_span_set'.1 ((span_tprod_eq_top (R := ℂ)).ge (Submodule.mem_top (x := y)))
  choose z hz using fun s => (x s).2
  simp only [← hz, sesqForm_sum_smul_eq_dotProduct_gram_mulVec, e]
  have (S : Finset I) : (of fun s t => ∏ i ∈ S, b i (z s i) (z t i)).PosSemidef := by
    induction S using Finset.induction_on with
    | empty => convert posSemidef_vecMulVec_self_star (fun _ : Fin N => (1 : ℂ)); ext; simp [vecMulVec]
    | insert i S hi ih =>
      simp only [Finset.prod_insert hi]
      exact (PosSemidef.of_dotProduct_mulVec_nonneg (M := of fun s t => b i (z s i) (z t i))
        (Matrix.ext fun s t => ((h i).symm _ _).symm) fun c => sesqForm_sum_smul_eq_dotProduct_gram_mulVec (fun s => z s i) c ▸ PositiveSemidefinite₂.nn (h i) _).hadamard ih
  exact (Complex.nonneg_iff.1 ((this _).dotProduct_mulVec_nonneg c)).1
variable {π : ∀ i, Rp (GLv (β.B i) v)}
theorem unitary_blockInducedRepresentation (g : ∀ i, (π i).Good) (u : ∀ i, ∃ B : (π i).Y →ₗ⋆[ℂ] (π i).Y →ₗ[ℂ] ℂ, IsPositiveSemidefiniteForm B ∧
    (∀ z, B z z = 0 → z = 0) ∧ ∀ g y y', B ((π i).π g y) ((π i).π g y') = B y y') : Ms.Un (BlockInducedRepresentation π) := by
  choose b0 p0 d0 i0 using u
  obtain ⟨b, pb, eb⟩ := exists_psd_form_tprod b0 p0
  have hb : ∀ l y y', b (tensorBlockRep π l y) (tensorBlockRep π l y') = b y y' := fun l y y' => by
    induction y using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | smul_tprod c x =>
      induction y' using PiTensorProduct.induction_on with
      | add x y hx hy => simp only [map_add, hx, hy]
      | smul_tprod c' x' => simp [tensorBlockRep_apply, eb, i0]
  choose x hx using fun i => @exists_ne _ (g i).2.1 0
  have nd (y) (hy : b y y = 0) : y = 0 := (((irred_ten g).2 (LinearMap.ker b.flip) fun l y hy => LinearMap.ext fun y' => by
      rw [← pi_inv' (π := tensorBlockRep π) l y', LinearMap.flip_apply, hb]; exact LinearMap.congr_fun hy _).resolve_right fun z =>
    Finset.prod_ne_zero_iff.2 (fun i _ => mt (d0 i _) (hx i)) ((eb x x).symm.trans
      (LinearMap.congr_fun (z.ge (Submodule.mem_top (x := tprod ℂ x))) (tprod ℂ x)))).le (LinearMap.ext (pb.rad hy))
  set D := glD v (Fin n)
  have : CompactSpace (IntegralGLSubgroup v (Fin n)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
  have ct : ∀ (f f' : ParabolicInducedSpace β π 0), Continuous fun x => b (f.1 x) (f'.1 x) := fun f f' =>
    (((mem_I.1 f.2).1.isLocallyConstant.prodMk (mem_I.1 f'.2).1.isLocallyConstant).comp fun p => b p.1 p.2).continuous
  have it : ∀ (f f' : ParabolicInducedSpace β π 0), Integrable (fun x : IntegralGLSubgroup v (Fin n) => b (f.1 x) (f'.1 x)) (normalizedHaar _ Set.univ) :=
    fun f f' => ((ct f f').comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eE : ∀ (p : PB v β) y y', b (BlockInducingRepresentation π p y) (BlockInducingRepresentation π p y') =
      ((leviHalfSumRealCharacter (BlockJacquetDatum v β) 0 (mu β) ((lv β).pm p) ^ 2)⁻¹ : ℝ) * b y y' := fun p y y' => by
    simp only [BlockInducingRepresentation, MonoidHom.comp_apply, tw_apply, map_smulₛₗ, LinearMap.smul_apply, hb, MonoidHom.inv_apply,
      Units.val_inv_eq_inv_val, leviModulus_eq_leviHalfSumRealCharacter, smul_eq_mul, map_inv₀, Complex.conj_ofReal, RingHom.id_apply]
    push_cast; ring
  have eK : ∀ (p : PB v β), p.1 ∈ D.K → ∀ y y', b (BlockInducingRepresentation π p y) (BlockInducingRepresentation π p y') = b y y' := fun p hp y y' => by
    obtain ⟨d, d1, d2⟩ := exists_blockParabolicModulus_eq_leviHalfSum p
    rw [eE, ← d2, mod_cpt (D.P_closed _) D.K_open D.K_cpt d1 hp]; simp
  have re (f : ParabolicInducedSpace β π 0) : (∫ x : IntegralGLSubgroup v (Fin n), b (f.1 x) (f.1 x) ∂normalizedHaar _ Set.univ).re =
      ∫ x : IntegralGLSubgroup v (Fin n), (b (f.1 x) (f.1 x)).re ∂normalizedHaar _ Set.univ := (integral_re (it f f)).symm
  refine ⟨LinearMap.mk₂'ₛₗ _ _ (fun f f' : ParabolicInducedSpace β π 0 => ∫ x : IntegralGLSubgroup v (Fin n), b (f.1 x) (f'.1 x) ∂normalizedHaar _ Set.univ)
    (fun f1 f2 f' => by simpa using integral_add (it f1 f') (it f2 f')) (fun c f f' => by simp [integral_const_mul])
    (fun f f1 f2 => by simpa using integral_add (it f f1) (it f f2)) (fun c f f' => by simp [integral_const_mul]),
    ⟨fun f f' => ?_, fun f => ?_⟩, fun f hf => ?_, fun x f f' => ?_⟩ <;> simp only [LinearMap.mk₂'ₛₗ_apply] at *
  · rw [← integral_conj]; simp only [← pb.symm]
  · rw [re]; exact integral_nonneg fun _ => pb.pos _
  · have z (k : IntegralGLSubgroup v (Fin n)) : (b (f.1 k) (f.1 k)).re = 0 := by_contra fun c =>
      (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := normalizedHaar _ Set.univ)
        (Complex.continuous_re.comp ((ct f f).comp continuous_subtype_val)) (HasCompactSupport.of_compactSpace _)
        (fun _ => pb.pos _) c).ne' ((re f).symm.trans (by rw [hf]; rfl))
    refine Subtype.ext (funext fun g => ?_)
    obtain ⟨p, k, a, c, rfl⟩ := D.iwa (mu β) trivial g
    exact ((mem_compactInduction_iff_mem_blockInduction.2 f.2).2.1 ⟨p, a⟩ k).trans (by
      rw [nd (f.1 k) (Complex.ext (z ⟨k, c⟩) (Complex.nonneg_iff.1 (PositiveSemidefinite₂.nn pb _)).2.symm), map_zero]; rfl)
  · refine integral_compact_mul_right_of_modulus (P := PB v β) (D.P_closed _) integralGLSubgroup_compact integralGLSubgroup_open (normalizedHaar _ (IntegralGLSubgroup v (Fin n))) haarGL_K
      (Set.eq_univ_of_forall fun g => ?_) (ct f f') (fun q hq h g => ?_) (fun p hp => ?_) x
    · obtain ⟨p, k, a, b, c⟩ := D.iwa (mu β) trivial g; exact ⟨p, a, k, b, c⟩
    · rw [(mem_compactInduction_iff_mem_blockInduction.2 f.2).2.1 ⟨q, hq⟩, (mem_compactInduction_iff_mem_blockInduction.2 f'.2).2.1 ⟨q, hq⟩, eK ⟨q, hq⟩ h]
    · obtain ⟨d, d1, d2⟩ := exists_blockParabolicModulus_eq_leviHalfSum ⟨p, hp⟩
      exact ⟨d, d1, fun g => by rw [(mem_compactInduction_iff_mem_blockInduction.2 f.2).2.1 ⟨p, hp⟩, (mem_compactInduction_iff_mem_blockInduction.2 f'.2).2.1 ⟨p, hp⟩, eE, d2]⟩
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
end
end
