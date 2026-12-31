import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.QuadraticStep
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.Hypotheses
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.ImageOfTwist
import Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.DworkHypersurface
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.Main
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.PolarisationForm
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.ChoiceOfFields
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.BrauerNesbitt
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.RationalStructure
import Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.SymmetricForms
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.TraceIdentityImpossible
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.Main
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.CyclotomicTower
import Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.Main
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.BigMonodromy
import Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.ReductionsAtOnePrime
import Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.QuadricCharts
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.TraceIdentity
section
open Matrix
noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase.TraceKernelSurjectivity
open DworkFamily.C.BrauerNesbittIrreducible₂
variable {K : Type} [Field K] {n : ℕ} {H : Type} [Group H]

lemma eq_zero_of_trace {A : Matrix (Fin n) (Fin n) K} (h : ∀ M, (A * M).trace = 0) : A = 0 := by
  ext i j
  have := h (Matrix.single j i 1)
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq] using this

lemma ker_sub {R : Type} [Ring R] [Algebra K R] (a b : R →ₐ[K] Matrix (Fin n) (Fin n) K)
    (hs : Function.Surjective b) (htr : ∀ x, (a x).trace = (b x).trace) {x : R} (hx : a x = 0) : b x = 0 :=
  eq_zero_of_trace fun M => by
    obtain ⟨y, rfl⟩ := hs M
    rw [← map_mul, ← htr, map_mul, hx, zero_mul, Matrix.trace_zero]

lemma surj_other {R : Type} [Ring R] [Algebra K R] (a b : R →ₐ[K] Matrix (Fin n) (Fin n) K)
    (hs : Function.Surjective a) (htr : ∀ x, (a x).trace = (b x).trace) : Function.Surjective b := by
  obtain ⟨s, hsec⟩ := a.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  have hsec' : ∀ M, a (s M) = M := fun M => LinearMap.congr_fun hsec M
  let T : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K := b.toLinearMap ∘ₗ s
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun M hM => ?_
    have := ker_sub b a hs (fun x => (htr x).symm) (x := s M) hM
    rwa [hsec'] at this
  have hsur := LinearMap.injective_iff_surjective.1 hinj
  intro M
  obtain ⟨N, hN⟩ := hsur M
  exact ⟨s N, hN⟩

lemma core0 {R : Type} [Ring R] [Algebra K R] (hn : 0 < n)
    (π₁ π₂ : R →ₐ[K] Matrix (Fin n) (Fin n) K) (hs : Function.Surjective π₁)
    (htr : ∀ x, (π₁ x).trace = (π₂ x).trace)
    (hirr : ∀ V : Submodule K (Fin n → K), (∀ x, ∀ v ∈ V, π₁ x *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) :
    ∃ Y : GL (Fin n) K, ∀ x, Y.val * π₁ x = π₂ x * Y.val := by
  have hs₂ := surj_other π₁ π₂ hs htr
  obtain ⟨v, hv0⟩ : ∃ v : Fin n → K, v ≠ 0 :=
    ⟨Pi.single ⟨0, hn⟩ 1, fun h => one_ne_zero (α := K) (by simpa using congrFun h ⟨0, hn⟩)⟩
  have hv' : ∀ d, π₁ d = 0 → π₂ d *ᵥ v = 0 := fun d hd => by
    rw [ker_sub π₁ π₂ hs₂ htr hd, Matrix.zero_mulVec]
  choose e he using fun ij : Fin n × Fin n => hs (Matrix.single ij.1 ij.2 (1 : K))
  obtain ⟨i₀, hi₀⟩ : ∃ i, π₂ (e (i, i)) *ᵥ v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv0
    have h0 := hv' (∑ i, e (i, i) - 1) (by
      simp only [map_sub, map_sum, he, map_one]
      rw [sub_eq_zero]
      ext a b
      rw [Matrix.sum_apply, Finset.sum_eq_single a (fun c _ hc => by simp [Matrix.single_apply, hc]) (by simp)]
      simp [Matrix.single_apply, Matrix.one_apply])
    simpa [Matrix.sub_mulVec, Matrix.sum_mulVec, hall] using h0
  set y : Fin n → Fin n → K := fun j => π₂ (e (j, i₀)) *ᵥ v with hy
  set Y : Matrix (Fin n) (Fin n) K := Matrix.of fun a j => y j a with hY
  have col : ∀ w, Y *ᵥ w = ∑ k, w k • y k := fun w => by
    ext a
    simp [Matrix.mulVec, dotProduct, hY, Finset.sum_apply, mul_comm]
  have inter : ∀ x, Y * π₁ x = π₂ x * Y := fun x => by
    have h : ∀ j, ∑ k, π₁ x k j • y k = π₂ x *ᵥ y j := fun j => by
      have h0 := hv' (∑ k, π₁ x k j • e (k, i₀) - x * e (j, i₀)) (by
        simp only [map_sub, map_sum, map_smul, map_mul, he]
        rw [sub_eq_zero]
        ext a b
        by_cases hb : i₀ = b <;> simp [Matrix.sum_apply, Matrix.single_apply, Matrix.mul_apply, hb])
      simp only [map_sub, map_sum, map_smul, map_mul, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec] at h0
      exact sub_eq_zero.1 h0
    ext a j
    have := congrFun (h j) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply]
    have e2 : (π₂ x * Y) a j = (π₂ x *ᵥ y j) a := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hY]
    rw [e2, ← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hker := hirr (LinearMap.ker Y.mulVecLin) fun x w hw => by
    have hw' : Y *ᵥ w = 0 := hw
    show Y *ᵥ (π₁ x *ᵥ w) = 0
    rw [Matrix.mulVec_mulVec, inter, ← Matrix.mulVec_mulVec, hw', Matrix.mulVec_zero]
  have hy0 : y i₀ ≠ 0 := hi₀
  rcases hker with h0 | h1
  · have inj : Function.Injective Y.mulVec := by
      have := LinearMap.ker_eq_bot.1 h0
      exact this
    obtain ⟨U, hU⟩ := Matrix.mulVec_injective_iff_isUnit.1 inj
    exact ⟨U, fun x => by rw [hU]; exact inter x⟩
  · exfalso
    have : Pi.single i₀ (1 : K) ∈ LinearMap.ker Y.mulVecLin := h1 ▸ Submodule.mem_top
    have h2 : Y *ᵥ Pi.single i₀ (1 : K) = 0 := this
    rw [col] at h2
    apply hy0
    simpa [Pi.single_apply] using h2

end DworkFamily.FontaineMazurCoprimeCase.TraceKernelSurjectivity

namespace DworkFamily.FontaineMazurCoprimeCase
open DworkFamily.C.BrauerNesbittIrreducible₂ DworkFamily.FontaineMazurCoprimeCase.TraceKernelSurjectivity

theorem brauerNesbittIrreducibleAnyChar_holds : BrauerNesbittIrreducibleAnyChar := by
  intro K _ _ n H _ ρ₁ ρ₂ htr hirr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun h => ?_⟩
    ext i
    exact i.elim0
  let F : (H →* GL (Fin n) K) → (MonoidAlgebra K H →ₐ[K] Matrix (Fin n) (Fin n) K) := fun ρ =>
    MonoidAlgebra.lift K (Matrix (Fin n) (Fin n) K) H ((Units.coeHom _).comp ρ)
  have hF : ∀ ρ h, F ρ (MonoidAlgebra.single h 1) = (ρ h).val := fun ρ h => by
    simp [F, MonoidAlgebra.lift_single]
  have hsurj : Function.Surjective (F ρ₁) := by
    have hspan := burnside_span_eq_top₂ hn ρ₁ hirr
    have hle : Submodule.span K (Set.range fun g => (ρ₁ g).val) ≤ LinearMap.range (F ρ₁).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      exact ⟨MonoidAlgebra.single g 1, hF ρ₁ g⟩
    rw [hspan, top_le_iff] at hle
    exact LinearMap.range_eq_top.1 hle
  have htr' : ∀ x, (F ρ₁ x).trace = (F ρ₂ x).trace := fun x => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, Matrix.trace_add, Matrix.trace_add, ha, hb]
    | single h c =>
      have e : MonoidAlgebra.single h c = c • MonoidAlgebra.single h (1 : K) := by simp
      rw [e, map_smul, map_smul, Matrix.trace_smul, Matrix.trace_smul, hF, hF, htr]
  obtain ⟨Y, hY⟩ := core0 hn (F ρ₁) (F ρ₂) hsurj htr' fun V hV => hirr V fun h v hv => by
    have := hV (MonoidAlgebra.single h 1) v hv
    rwa [hF] at this
  refine ⟨Y, fun h => ?_⟩
  have := hY (MonoidAlgebra.single h 1)
  rw [hF, hF] at this
  have e : Y * ρ₁ h = ρ₂ h * Y := Units.ext this
  rw [e, mul_inv_cancel_right]

end DworkFamily.FontaineMazurCoprimeCase
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase.FamilySquareSmallPrime
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.M DworkFamily.Q DworkFamily.Q.FamilyRationalStructure DworkFamily.ResidualMatchingAllRanks.FamilyDetClassAnyRank

section fam
variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J)

lemma conj_monodromy_rational_of_not_dvd (P : IsDworkParameterAnyRank N n u) {f : ℕ} (hq : p ^ f ≡ 1 [MOD N]) (hnp : ¬ p ∣ n) (Y : GL (Fin n) (kl p))
    (h1 : ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ, C.Fix (p ^ f) ((μ : kl p) • (Y⁻¹.val * (F.rhob g).val * Y.val)))
    (h2 : ∀ A : GL (Fin n) (kl p), C.Fix (p ^ f) A.val → A.val.det = 1 → ∃ g, Geo g ∧
      C.inn (F.rhob g).val = C.inn (Y.val * A.val * Y⁻¹.val))
    (g : GK) (hg : ScalesParameterByRootOfUnity N n u g) : C.Fix (p ^ f) (Y⁻¹.val * (F.rhob g).val * Y.val) := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have hn0 : 0 < n := P.np.pos
  have hnK : (n : kl p) ≠ 0 := fun h => hnp ((CharP.cast_eq_zero_iff (kl p) p n).1 h)
  obtain ⟨μ, hμ⟩ := h1 g hg
  set M := Y⁻¹.val * (F.rhob g).val * Y.val with hM
  have hMu : M = (Y⁻¹ * F.rhob g * Y).val := rfl
  have hμ0 : (μ : kl p) ≠ 0 := μ.ne_zero
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hB0 : (μ : kl p) • M ≠ 0 := by
    intro h
    have hM0 : M = 0 := (smul_eq_zero.1 h).resolve_left hμ0
    rw [hMu] at hM0
    exact (Y⁻¹ * F.rhob g * Y).ne_zero hM0
  obtain ⟨A, hAf, hAd, hAt, hBA⟩ := exA p f hnK _ hB0
  let AG : GL (Fin n) (kl p) := Matrix.GeneralLinearGroup.mkOfDetNeZero A (by rw [hAd]; exact one_ne_zero)
  have hAG : AG.val = A := rfl
  obtain ⟨k, hk, hinn⟩ := h2 AG hAf hAd
  obtain ⟨c, hc⟩ := C.InnerOuterScalars.sc1 hn0 (F.rhob k) (Y * AG * Y⁻¹) hinn
  have hki := DworkFamily.DworkMonodromyAllRanks.GoursatStructureAnyRank.mem_groupZero_of_geometric P k hk
  have hgk : ScalesParameterByRootOfUnity N n u (g * k) := by
    obtain ⟨σ, a, z, ho, ha, hO, hz, ht⟩ := hg
    refine ⟨σ, a, z, fun x => ?_, ha, hO, hz, ?_⟩
    · show g (k (kc x)) = _
      rw [hk.1 x]; exact ho x
    · show g (k tt) = _
      rw [hk.2]; exact ht
  have t1 : (F.rhob k).val.trace = (c : kl p) * A.trace := by
    rw [hc, Matrix.trace_smul, smul_eq_mul]
    congr 1
    exact Matrix.trace_units_conj Y A
  have t2 : (F.rhob (g * k)).val.trace = (μ : kl p)⁻¹ * (c * ((μ : kl p) • M * A).trace) := by
    rw [F.mul g k hg hki, Units.val_mul, hc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have : ((F.rhob g).val * (Y * AG * Y⁻¹).val).trace = (M * A).trace := by
      rw [hM, ← hAG]
      show ((F.rhob g).val * (Y.val * AG.val * Y⁻¹.val)).trace = _
      rw [Matrix.mul_assoc (Y⁻¹.val * (F.rhob g).val), Matrix.mul_assoc Y⁻¹.val, Matrix.trace_mul_comm Y⁻¹.val]
      simp only [Matrix.mul_assoc]
    rw [this]
    field_simp
  have rk := F.ratG k hki f hq
  have rgk := F.ratG _ hgk f hq
  have tA := fix_tr p f hAf
  have tBA := fix_dot p f hμ hAf
  have hc1 : (c : kl p) ^ (p ^ f) = c := by
    rw [t1, mul_pow, tA] at rk
    exact mul_right_cancel₀ hAt rk
  have hμ1 : ((μ : kl p)⁻¹) ^ (p ^ f) = (μ : kl p)⁻¹ := by
    rw [t2, mul_pow, mul_pow, hc1, tBA] at rgk
    exact mul_right_cancel₀ (mul_ne_zero c.ne_zero hBA) rgk
  intro a b
  have e : M a b = (μ : kl p)⁻¹ * ((μ : kl p) • M) a b := by
    rw [Matrix.smul_apply, smul_eq_mul]; field_simp
  rw [e, mul_pow, hμ1, hμ a b]

end fam

theorem family_square_of_det_pow {N n u p f l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (P : IsDworkParameterAnyRank N n u)
    (hq : p ^ f ≡ 1 [MOD N]) (hnp : ¬ p ∣ n) (gr : BigMonodromyGoursatFq Fp Fl (p ^ f)) (k0 : K0 N n u ≤ L)
    (detc : ∀ g ∈ Gal L, ∃ x : kl p, x ^ (p ^ f) = x ∧ x ^ n = (red (Fp.R 1 0) g).val.det) :
    FamSq Fp (p ^ f) L := by
  obtain ⟨Y, h1, h2⟩ := gr.sl
  refine ⟨Y, h1, h2, ?_⟩
  intro g σ hov hσ hg
  obtain ⟨σ', a, z, ho', ha, hO, hz, ht⟩ := hg
  have e : σ' = σ := AlgEquiv.ext fun x => MoretBaillyTheory.SimpleRootsOfFibre.cH_injective _ _ ((ho' x).symm.trans (hov x))
  subst e
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 (0 : Qb)
  obtain ⟨X, hX⟩ := Fp.spec0 p0
  have hN0 : N ≠ 0 := by have := P.three; omega
  have hz0 : z ≠ 0 := fun h => by
    rw [h, zero_pow hN0] at hz; exact zero_ne_one hz
  obtain ⟨s, hso, hst, hsd, -⟩ := MonodromyTraceIdentity.exists_decomposition_elt_scaling p0 σ' z hz0 (by simp)
  have hs : ScalesParameterByRootOfUnity N n u s := ⟨σ', a, z, hso, ha, hO, hz, hst⟩
  have hr := hX s σ' z hs hsd hst
  have hk : Geo (s⁻¹ * g) := MonodromyTraceIdentity.geo_of hso ho' hst ht
  have hki := DworkFamily.DworkMonodromyAllRanks.GoursatStructureAnyRank.mem_groupZero_of_geometric P _ hk
  have hmul : Fp.rhob g = Fp.rhob s * Fp.rhob (s⁻¹ * g) := by
    rw [← Fp.mul s _ hs hki, mul_inv_cancel_left]
  have hM : Y⁻¹ * Fp.rhob g * (Fp.rhob (s⁻¹ * g))⁻¹ * Y = Y⁻¹ * Fp.rhob s * Y := by
    rw [hmul]; group
  have hK : σ' ∈ Gal (K0 N n u) := Gal_anti k0 hσ
  set z' : Qb := σ'⁻¹ z with hz'
  have hz'N : z' ^ N = 1 := by
    rw [hz', ← map_pow, hz, map_one]
  have hσz : σ' z' = z := by
    rw [hz']; exact AlgEquiv.apply_symm_apply σ' z
  have hv := Fp.v0mul σ' 1 1 z' hK (one_mem _) (one_pow _) hz'N
  rw [mul_one, one_mul, hσz, Fp.v0R σ' hK] at hv
  obtain ⟨x, hx1, hx2⟩ := detc σ' hσ
  have hdet : (Fp.rhob s).val.det = x ^ n := by
    rw [hr, hv, hx2]
    have d1 := det_reduction_V0_eq_one Fp P hz'N
    have e1 : rd (Fp.R 1 0 σ' * Fp.V0 1 z') = red (Fp.R 1 0) σ' * rd (Fp.V0 1 z') := map_mul _ _ _
    rw [e1]
    simp only [Units.val_mul, Matrix.det_mul, d1, mul_one]
    rw [mul_comm (X.val.det), mul_assoc]
    have : X.val.det * (X⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [this, mul_one]
  refine ⟨s⁻¹ * g, hk, 1, ?_, x, hx1, ?_⟩
  · rw [hM, Units.val_one, one_smul]
    exact conj_monodromy_rational_of_not_dvd Fp P hq hnp Y h1 h2 s hs
  · rw [hM, Units.val_one, one_smul, ← hdet]
    simp only [Units.val_mul, Matrix.det_mul]
    have : Y.val.det * (Y⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [mul_comm, ← mul_assoc, this, one_mul]

end DworkFamily.FontaineMazurCoprimeCase.FamilySquareSmallPrime

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section

namespace DworkFamily.FontaineMazurCoprimeCase.MonodromyPolarisationSmallPrime
open DworkFamily DworkFamily.Q DworkFamily.Q.R DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr DworkFamily.R.P DworkFamily.M.MonodromyDecompositionGroup
open DworkFamily.M.DworkMonodromyPermutation (tt_ne root_const)

theorem dwork_goursat_class_smallPrime {N n u p l f : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
    (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S) (hP : IsDworkParameterAnyRank N n u) (hf : 0 < f) (hdv : ¬ p ∣ n)
    (GR : BigMonodromyGoursatFq Fp Fl (p ^ f)) (Y : GL (Fin n) (kl p)) (hrat : ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
      C.Fix (p ^ f) ((μ : kl p) • (Y⁻¹.val * (Fp.rhob g).val * Y.val)))
    (hsl : ∀ A : GL (Fin n) (kl p), C.Fix (p ^ f) A.val → A.val.det = 1 → ∃ g, Geo g ∧
      C.inn (Fp.rhob g).val = C.inn (Y.val * A.val * Y⁻¹.val)) :
    ∀ (Ap : PolarisedRepWithAdjoint S L n (kl p)) (Al : PolarisedRepWithAdjoint S L n (kl l)),
      (∀ h, Ap.ρ h = Y⁻¹ * Fp.rhob (Θ.g h) * Y) → (∀ h, Al.ρ h = 1⁻¹ * Fl.rhob (Θ.g h) * 1) → GoursatRationalStructure (p ^ f) Ap Al := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have pp : p.Prime := Fact.out
  have n0 : 0 < n := hP.np.pos
  have n2 : 2 ≤ n := hP.np.one_lt
  have q1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ pp.pos
  intro Ap Al hAp hAl
  have rat : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f) (Ap.ρ h) := by
    intro h hh
    obtain ⟨μ, hμ⟩ := hrat _ (Θ.in0 h hh)
    refine ⟨μ, ?_⟩
    rw [hAp h]
    simpa [Units.val_mul, Matrix.coe_units_inv] using hμ
  have big : ∀ A : GL (Fin n) (kl p), C.Fix (p ^ f) A.val → A.val.det = 1 →
      ∃ k, S.σ k = 1 ∧ C.inn (Ap.ρ k).val = C.inn A.val := by
    intro A hA hd
    obtain ⟨g, hg, hi⟩ := hsl A hA hd
    obtain ⟨k, hk, rfl⟩ := Θ.geo' g hg
    refine ⟨k, hk, ?_⟩
    have h1 : C.inn (Fp.rhob (Θ.g k)).val = C.inn (Y * A * Y⁻¹).val := by
      simpa [Units.val_mul, Matrix.coe_units_inv] using hi
    have h2 := D.innerAut_conj_congr Y _ _ h1
    rw [hAp k, h2]
    congr 2
    group
  have one : (1 : G) ∈ Gal L := (Gal L).one_mem
  refine ⟨rat, ?_, ?_, ?_⟩
  · intro h hout
    have key := C.projective_normaliser_SL p (kl p) n f (Ap.J h) hf n2 hdv ?_
    · simpa [IsProjRational] using key
    intro A hA hd
    let B : GL (Fin n) (kl p) := ⟨(A⁻¹).valᵀ, A.valᵀ, by
      rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
    have hBf : C.Fix (p ^ f) B.val := fun i j => fix_inv A hA j i
    have hBd : B.val.det = 1 := by
      have h1 : (A⁻¹).val.det * A.val.det = 1 := by
        rw [← Matrix.det_mul]; simp
      show ((A⁻¹).valᵀ).det = 1
      rw [Matrix.det_transpose]
      rwa [hd, mul_one] at h1
    obtain ⟨k, hk, hi⟩ := big B hBf hBd
    obtain ⟨c', hc⟩ := ((C.scale₃ n (kl p) (Ap.ρ k) B 1 1 n0).1 hi)
    have hinv : ((Ap.ρ k)⁻¹).val = ((c'⁻¹ : (kl p)ˣ) : kl p) • A.valᵀ := by
      apply D.inv_val_of
      rw [hc, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have : B.val * A.valᵀ = 1 := B.val_inv ▸ rfl
      rw [this]; simp
    have hkin : S.σ k ∈ Gal L := hk ▸ one
    have hcin : S.σ (h * k * h⁻¹) ∈ Gal L := by
      simp [map_mul, map_inv, hk, one]
    obtain ⟨μ, hμ⟩ := rat _ hcin
    rw [Ap.pol h k hout hkin, hinv, Matrix.transpose_smul, Matrix.transpose_transpose] at hμ
    refine ⟨μ * Ap.lam k * c'⁻¹, ?_⟩
    convert hμ using 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.val_mul, mul_assoc]
  · rintro M ⟨μ, hμ, e, ep, en⟩
    have hdet0 : ((μ : kl p) • M.val).det ≠ 0 := by
      rw [Matrix.det_smul]
      have : M.val.det ≠ 0 := by
        have := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
        exact this.ne_zero
      exact mul_ne_zero (pow_ne_zero _ μ.ne_zero) this
    have e0 : e ≠ 0 := fun h0 => hdet0 (by rw [← en, h0, zero_pow n0.ne'])
    let eu : (kl p)ˣ := Units.mk0 e e0
    obtain ⟨A, hAv⟩ := D.gl_smul (eu⁻¹ * μ) M
    have hAe : A.val = ((eu⁻¹ : (kl p)ˣ) : kl p) • ((μ : kl p) • M.val) := by
      rw [hAv, smul_smul]; simp
    have hAf : C.Fix (p ^ f) A.val := by
      rw [hAe]
      exact Fr.fix_smul hμ (by simp [eu, ep])
    have hAd : A.val.det = 1 := by
      rw [hAe, Matrix.det_smul, ← en, Fintype.card_fin]
      simp [eu, e0]
    obtain ⟨k, hk, hi⟩ := big A hAf hAd
    refine ⟨k, hk, ?_⟩
    rw [Ap.adi k (hk ▸ one), hi]
    exact D.innerAut_units_smul A M _ hAv
  · intro k₁ k₂ h₁ h₂
    obtain ⟨g, hg, e₁, e₂⟩ := GR.goursat_joint_surjective _ _ (Θ.geo k₁ h₁) (Θ.geo k₂ h₂)
    obtain ⟨k, hk, rfl⟩ := Θ.geo' g hg
    refine ⟨k, hk, ?_, ?_⟩
    · apply DFunLike.coe_injective
      rw [Ap.adi k (hk ▸ one), Ap.adi k₁ (h₁ ▸ one), hAp, hAp]
      exact D.innerAut_conj_congr Y _ _ e₁
    · apply DFunLike.coe_injective
      rw [Al.adi k (hk ▸ one), Al.adi k₂ (h₂ ▸ one), hAl, hAl]
      exact D.innerAut_conj_congr 1 _ _ e₂

end DworkFamily.FontaineMazurCoprimeCase.MonodromyPolarisationSmallPrime
end
end
section

namespace DworkFamily.DworkTraceIdentitySmallPrimes

theorem case_one_exclusion_smallPrime : DworkMonodromyCaseOneTrivialInertia := dworkMonodromyCaseOneTrivialInertia_of dwork_trace_identity_zero killX0

end DworkFamily.DworkTraceIdentitySmallPrimes

end
