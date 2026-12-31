import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.HarrisTrickStatement
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.BaseChangeSupport
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb isobaricInfinitesimalCharacter ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.E.IsobaricFrobeniusEigenvalues
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.hv hiding tI tw_stab hasFrobenius_of_weakBaseChange isobaricInner_tower_eq_relIndex_mul frobeniusEigenvalues_isobaric_sum dec frobeniusEigenvalues_isobaric_singleton hasFrobenius_of_isAttachedIntegerExponent frobeniusEigenvalues_eq_sum_of_eq_map attached_of_twist harrisField_normal_over_quadratic rel_c tr_W isUnitaryConjSelfDual_of_twist_conjHecke comm_cc regularAlgebraic_of_infChar_int_nodup
open HalfExponentBaseChange (sq tF sq_ne sq_add sq_two sq_pow isAttachedHalfExponent_iff)
variable {K K' a a' Mt L₂ : Fld} [NumberField K] [NumberField K'] [NumberField a] [NumberField a'] [NumberField Mt]
  [NumberField L₂] {n c : ℕ} {σ : Fin c → G} {l : ℕ} [Fact l.Prime]

def tI (A : Isob K) (e : ℤ) (P : Ideal Zb) : Multiset ℂ :=
  if hP : P.IsMaximal then (satI A (pt K P hP).v).map fun α => sq K P e * α else 0

theorem tw_stab (S : da.Sp) {d s σ' η} (C : CycExt a a' d s σ' η) (hd : d.Prime) {A : Isob a} (uA : AutomorphicTensorProduct.Unit A)
    {ι : Ql l ≃+* ℂ} {m : ℕ} {T : Rep m (Ql l)} {e : ℤ} (rT : AutomorphicRepresentationsGL.IsRepQ (Gal a) T) (f : AutomorphicRepresentationsGL.HasFr a ι T (tI A e))
    (h0 : ∀ g ∈ Gal a, g ∉ Gal a' → (T g).val.trace = 0) : AutomorphicTensorProduct.twI η A = A := by
  obtain ⟨χ, hχ, ar⟩ := C.eta
  have hc : Continuous χ := AutomorphicRepresentationsGL.cont_fin (N := a') inferInstance fun g hg => (hχ g).2 hg
  refine S.smo _ _ _ (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist (BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime C hd) uA) uA ?_
  have key : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ hP : P.IsMaximal, (satI A (pt a P hP).v).map (· * (η.loc (pt a P hP).v (SymplecticTransfer.unif _) : ℂ)) =
      satI A (pt a P hP).v := by
    refine ((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and f (AutomorphicRepresentationsGL.ae_Ine_le_gal (N := a') inferInstance)).and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.eta_unr_ae η))).mono
      fun P hP' H hP => ?_
    obtain ⟨⟨f1, i⟩, u⟩ := H
    have u := u hP
    have := hP
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob a P
    have q0 : sq a P e ≠ 0 := sq_ne a hP e
    obtain ⟨hw, hi⟩ := AutomorphicRepresentationsGL.frob_phi WeilDeligneTheory.weil inferInstance hP hφ
    have e1 := artin_local_uniformizer_eq_frobenius hc ar hP u hw
    have e2 : χ ⟨φ, hφ.1⟩ * χ ⟨_, hw⟩ = 1 := by
      rw [← map_mul]; exact (hχ _).2 (i hi.1)
    set c₀ : ℂˣ := χ ⟨_, hw⟩ with hc₀
    have e3 : ∀ m : ℕ, φ ^ m ∈ Gal a' → (c₀ : ℂ) ^ m = 1 := fun m hm => by
      have h1 : χ ⟨φ, hφ.1⟩ ^ m = 1 := by
        rw [← map_pow]; exact (hχ _).2 hm
      have h2 : c₀ ^ m = 1 := by
        have := congrArg (· ^ m) e2
        simpa [mul_pow, h1] using this
      rw [← Units.val_pow_eq_pow_val, h2, Units.val_one]
    set M := tI A e P with hM
    have hM' : M = (satI A (pt a P hP).v).map fun α => sq a P e * α := dif_pos hP
    have ps : M.map (· * (c₀ : ℂ)) = M := AutomorphicRepresentationsGL.psum_inj fun m => by
      simp only [Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_right]
      by_cases hm : φ ^ m ∈ Gal a'
      · rw [e3 m hm, mul_one]
      · have t := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (f1.2 φ hφ) m
        have g1 : ((φ⁻¹) ^ m) ∉ Gal a' := fun q => hm (by simpa using inv_mem q)
        have t0 := h0 _ (pow_mem (inv_mem hφ.1) m) g1
        rw [rT.1.pow (inv_mem hφ.1)] at t0
        have t1 : ((T φ⁻¹).val ^ m).trace = 0 := by rw [← Units.val_pow_eq_pow_val]; exact t0
        rw [t1, map_zero] at t
        rw [← t, zero_mul]
    rw [e1]
    refine Multiset.map_injective (mul_right_injective₀ q0) ?_
    rw [← hM', ← ps, hM', Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun α _ => by simp [mul_assoc]
  have k2 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof (k := a) key
  filter_upwards [BaseChangeAndInduction.ae_tw S.glob A η, k2] with v e1 e2
  have e3 := e2 (ptV a v).max
  rw [ka.place_point_of_place] at e3
  rw [e1, e3]

lemma isobaricTrace_sum {I : Type} (s : Finset I) (A : I → Isob K) (e : ℤ) {P : Ideal Zb} (hP : P.IsMaximal) :
    tI (∑ i ∈ s, A i) e P = ∑ i ∈ s, tI (A i) e P := by
  simp only [tI, dif_pos hP, da.satake_isobaric_sum₂, da.multiset_map_finset_sum₂₃]

theorem dec (S : da.Sp) (N : da.Nor L₂ Mt) (h1 : ∀ j, σ j ∈ Gal L₂) (h2 : ∀ g ∈ Gal L₂, ∃! j, (σ j)⁻¹ * g ∈ Gal Mt)
    {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)} {R : Rep n (Ol l)} (I : TensorProductLifting.IsInd L₂ Mt σ θ W) (le : L₂ ≤ Mt)
    (rR : IsRep (Gal Mt) R) (rW : IsRep (Gal Mt) W) {κ : Hecke Mt} (uκ : BaseChangeAndInduction.UH κ) {ι : Ql l ≃+* ℂ} {e e' : ℤ} (aκ : PolarisedDeformation.IsAttachedIntegerExponent κ.cusp ι e' (c1 θ))
    {A₀ C₀ : Isob Mt} (uA : AutomorphicTensorProduct.Unit A₀) (uC : AutomorphicTensorProduct.Unit C₀) (fA : AutomorphicRepresentationsGL.HasFr Mt ι (gen R) (tI A₀ e))
    (fC : AutomorphicRepresentationsGL.HasFr Mt ι (gen (tn R W)) (tI C₀ (e + 2 * e'))) : C₀ = ∑ j, AutomorphicTensorProduct.twI (kj κ σ j) A₀ := by
  obtain ⟨r1, -, f1⟩ := ka.isAttachedIntegerExponent_iff.1 aκ
  have uj : ∀ j, BaseChangeAndInduction.UH (kj κ σ j) := fun j x => uκ _
  have uB : AutomorphicTensorProduct.Unit (∑ j, AutomorphicTensorProduct.twI (kj κ σ j) A₀) := da.unit_sum _ fun j _ => BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist (uj j) uA
  have rq := AutomorphicRepresentationsGL.isRep_genericFibre r1
  have fj : ∀ j, AutomorphicRepresentationsGL.HasFr Mt ι (fun g => gen (c1 θ) ((σ j)⁻¹ * g * ((σ j)⁻¹)⁻¹)) (ka.tF (kj κ σ j).cusp e') := fun j => by
    have := hasFrobenius_conj S.glob N (inv_mem (h1 j)) one_pos rq f1
    rwa [LocalCoefficients.BaseChangeRankOne.cusp_conj_eq_cjH_cusp] at this
  have key : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ hP : P.IsMaximal, tI C₀ (e + 2 * e') P = tI (∑ j, AutomorphicTensorProduct.twI (kj κ σ j) A₀) (e + 2 * e') P := by
    refine (((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and fA fC).and (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.all Finset.univ fun j => fj j)).and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance
      (eventually_all.2 fun j => sat_tens S.glob A₀ (kj κ σ j)))).mono fun P hP' H hP => ?_
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := H
    have := hP
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob Mt P
    have a4 : ∀ j, satI _ (pt Mt P hP).v = AutomorphicTensorProduct.tens (satI A₀ (pt Mt P hP).v) (satI {cf (kj κ σ j).cusp one_pos} (pt Mt P hP).v) := a4 hP
    have e1 : tI (∑ j, AutomorphicTensorProduct.twI (kj κ σ j) A₀) (e + 2 * e') P = ∑ j, AutomorphicTensorProduct.tens (tI A₀ e P) (ka.tF (kj κ σ j).cusp e' P) := by
      rw [isobaricTrace_sum _ _ _ hP]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tI, tI, ka.tF, dif_pos hP, dif_pos hP, dif_pos hP, a4 j, ka.tens_map, ka.satake_isobaric_singleton, sq_add Mt hP, sq_two]
    rw [e1]
    refine AutomorphicRepresentationsGL.psum_inj fun m => ?_
    have hφ' := inv_mem hφ.1
    have hg : φ⁻¹ ^ m ∈ Gal Mt := pow_mem hφ' m
    have rT := AutomorphicRepresentationsGL.isRep_genericFibre (ka.isRep_tensorRep rR rW)
    have t1 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a2.2 φ hφ) m
    have t2 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a1.2 φ hφ) m
    rw [← Units.val_pow_eq_pow_val, ← rT.1.pow hφ'] at t1
    rw [← Units.val_pow_eq_pow_val, ← (AutomorphicRepresentationsGL.isRep_genericFibre rR).1.pow hφ'] at t2
    rw [← t1, da.multiset_map_finset_sum₂₃, Multiset.sum_sum]
    simp only [ka.psum_tens, ← t2]
    have t3 : ∀ j, ((ka.tF (kj κ σ j).cusp e' P).map (· ^ m)).sum = ι ((θ ((σ j)⁻¹ * φ⁻¹ ^ m * σ j) : Ol l) : Ql l) := fun j => by
      have y : (σ j)⁻¹ * φ⁻¹ * ((σ j)⁻¹)⁻¹ ∈ Gal Mt := N _ (inv_mem (h1 j)) _ hφ'
      have t := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom ((a3 j (Finset.mem_univ _)).2 φ hφ) m
      rw [← Units.val_pow_eq_pow_val, ← rq.1.pow y, conj_pow, inv_inv] at t
      rw [← t, Matrix.trace_fin_one, quotientKrullDim.c1_val]
      rfl
    simp only [t3]
    have t4 : (gen (tn R W) (φ⁻¹ ^ m)).val.trace = (gen R (φ⁻¹ ^ m)).val.trace * (gen W (φ⁻¹ ^ m)).val.trace := by
      rw [kf.generic_tensorRep, ka.tensorRep_val₃, ka.trace_kr₂]
    rw [t4, da.ind_diag N le h1 h2 I hg, Matrix.trace_diagonal, map_mul, map_sum, Finset.mul_sum]
    rfl
  refine S.smo _ _ _ uC uB ?_
  filter_upwards [AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof (k := Mt) key] with v H
  have H' := H (ptV Mt v).max
  rw [tI, tI, dif_pos (ptV Mt v).max, dif_pos (ptV Mt v).max, ka.place_point_of_place] at H'
  exact Multiset.map_injective (mul_right_injective₀ (sq_ne Mt (ptV Mt v).max (e + 2 * e'))) H'

end AutomorphyLifting.E.IsobaricFrobeniusEigenvalues
