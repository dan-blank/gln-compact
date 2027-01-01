import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SmoothingAverages
import Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.TwistOverCM
import Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.Main
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.Main
import Functoriality.SmallRank.TraceFormula.TwistedAssembly.Main
import Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.FromTwistedTraceFormula
/-! ## References
* The case of weight two in even degree: G. Chenevier and M. Harris, Construction of automorphic Galois representations II, Cambridge J. Math. 1 (2013); first proved by R. Taylor, Invent. Math. 98 (1989) (seen only as quoted).
* Split places: D. Ramakrishnan, arXiv 1806.08429. -/
open scoped NumberField Classical
open NumberField Filter Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicTensorProduct hiding Pl
open AutomorphicRepresentationsGL (Cusp Hecke)
open UnitarySimilitudeShimura (qw Over HasFrobeniusCharpoly)
open UnitaryTraceFormula UnitaryTraceFormula.HeckePolynomialLimits
open TotallyRealModularity.ChebotarevDegreeOne₃ (HasComplexParametersPlusMinusOne)
noncomputable section
namespace HilbertGaloisRepresentation.A
variable {K : Fld} [NumberField K] [IsCMField K]
/-- A cusp form with the parameters (1,0), (-1,0) at infinity and conjugate-dual Satake parameters is conjugate self-dual. -/
theorem conj_eq_dual (P : Cusp K (Fin 2)) (u : P.Unitary) (c1 : ∀ φ, CyclicBaseChange.Cong 1 (CyclicBaseChange.exI φ (cf P two_pos)))
    (s : ∀ᶠ w in cofinite, conjPlace K w ≠ w → satI ({cf P two_pos} : Isob K) (conjPlace K w) = (satI ({cf P two_pos} : Isob K) w).map (·⁻¹)) :
    P.cj (IsCMField.complexConj K).toRingEquiv = P.dual := by
  have inj : Function.Injective (conjPlace K) := Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆
  have sP : ∀ w, satI ({cf P two_pos} : Isob K) w = sat (P.loc w) := fun w => by rw [satI, Multiset.singleton_bind]
  have e : ({cf P two_pos} : Isob K) = {TwistInfinitesimalCharacter.ConjugateDual₂ (cf P two_pos)} := by
    refine AttachedGaloisRepresentation.strongMultiplicityOneSplit_holds
      (SpectralExpansionConsequences.in1 (spec_of TwistedTraceFormula.spec)) K _ _
      (fun π m => by
        rw [Multiset.mem_singleton.1 m]
        exact ⟨u, (inferInstance : Nonempty (K →+* ℂ)).some, c1 _⟩) ?_
    filter_upwards [s, inj.tendsto_cofinite.eventually (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P)] with w h h' ne
    have d := TwistInfinitesimalCharacter.satake_conjugateDual CyclicBaseChange.Top.inn (cf P two_pos) u w h'
    have h := h ne
    rw [sP, sP] at h
    rw [sP, satI, Multiset.singleton_bind, d]
    refine .trans ?_ (congrArg (Multiset.map (·⁻¹)) h).symm
    simp
  have := congrArg Cusp.dual (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val (Multiset.singleton_inj.1 e))).2)
  exact (this.trans (AutomorphicRepresentationsGL.Cusp.dual_dual _)).symm
/-- The Galois character of a Hecke character with parameters (1,0) or (-1,0) at infinity, twisted by a square root of the norm. -/
theorem character_galois {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin 1)) (h : HasComplexParametersPlusMinusOne π) :
    ∃ r : Rep 1 (Ol l), IsRep (Gal K) r ∧ ∀ (w : Pl K) (v : Over K w), w ∉ ovP K l → (π.loc w).Sph →
      HasFrobeniusCharpoly ι K v.P r (NormalizedHeckePolynomial 2 w (sat (π.loc w))) := by
  obtain ⟨χ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke π
  obtain ⟨a, ν, hν⟩ := TotallyRealModularity.ChebotarevDegreeOne₃.nu_of ι h
  refine ⟨PolarisedDeformation.c1 ν, TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => hν.ch, fun w v hw s => ?_⟩
  have un : χ.Unr w := RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.sph_unr χ w s
  have F := CMHeckeCharacter.frob_w ι ν hν.rc v.max (fun c => hw (by
    show (l : 𝓞 K) ∈ w.asIdeal
    rw [v.ov, Ideal.mem_comap]
    simpa using c)) v.ov (TotallyRealModularity.ChebotarevDegreeOne₃.mul_unr un)
  rw [TotallyRealModularity.ChebotarevDegreeOne₃.mul_unif] at F
  have q : ((SymplecticTransfer.qv w : ℂ)) ^ (((2 : ℕ) - 1 : ℂ) / 2) = ((√(SymplecticTransfer.qv w : ℝ) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (SymplecticTransfer.residueCard_pos₃ w).le]
    norm_num
  rw [PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton χ un, NormalizedHeckePolynomial, Multiset.map_singleton, Multiset.prod_singleton, q]
  exact F
theorem inf_cusp (P : Cusp K (Fin 2))
    (h : ∀ w, TotallyRealFunctoriality.coI ({cf P two_pos} : Isob K) w = {(1, 0), (-1, 0)}) (τ : K →+* ℂ) : P.inf τ = {1 / 2, -1 / 2} := by
  have := TotallyRealModularity.WeierstrassTwists.inf_A _ h τ
  rwa [Multiset.singleton_bind] at this
theorem weight_and_duality (P : Cusp K (Fin 2)) (u : P.Unitary)
    (h : ∀ w, TotallyRealFunctoriality.coI ({cf P two_pos} : Isob K) w = {(1, 0), (-1, 0)})
    (s : ∀ᶠ w in cofinite, conjPlace K w ≠ w → satI ({cf P two_pos} : Isob K) (conjPlace K w) = (satI ({cf P two_pos} : Isob K) w).map (·⁻¹)) :
    P.IsRegularAlgebraicConjSelfDual ∧ P.Wt 0 := by
  have wt : P.Wt 0 := fun τ => ⟨antitone_const, by
    rw [inf_cusp P h τ]
    simp [Fin.univ_val_map, List.ofFn_succ, AutomorphicRepresentationsGL.rhoB]
    norm_num
    exact Multiset.pair_comm _ _⟩
  refine ⟨⟨⟨0, wt⟩, conj_eq_dual P u (fun φ => ?_) s⟩, wt⟩
  have e : CyclicBaseChange.exI φ (cf P two_pos) = {1 / 2, -1 / 2} := by
    have := congrArg (Multiset.map Complex.re) (inf_cusp P h φ)
    refine this.trans ?_
    norm_num
  rw [e]
  intro a ha b hb
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, by norm_num⟩]
omit [IsCMField K] in
theorem two_characters {B : Isob K} (h : ∀ c ∈ B, c.rk = 1) (r : rank B = 2) : ∃ π₁ π₂ : Cusp K (Fin 1), B = {cf π₁ one_pos, cf π₂ one_pos} := by
  have c : Multiset.card B = 2 := by
    rw [rank, Multiset.map_congr rfl h, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one] at r
    exact r
  obtain ⟨⟨⟨n, π₁⟩, hn⟩, ⟨⟨m, π₂⟩, hm⟩, rfl⟩ := Multiset.card_eq_two.1 c
  obtain rfl : n = 1 := h _ (Multiset.mem_cons_self _ _)
  obtain rfl : m = 1 := h _ (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))
  exact ⟨π₁, π₂, rfl⟩
omit [IsCMField K] in
theorem one_cusp_form {B : Isob K} (h : ¬ ∀ c ∈ B, c.rk = 1) (r : rank B = 2) : ∃ P : Cusp K (Fin 2), B = {cf P two_pos} := by
  push Not at h
  obtain ⟨c, hc, h1⟩ := h
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hc
  have r : c.rk + (t.map CF.rk).sum = 2 := by rw [← r, rank, Multiset.map_cons, Multiset.sum_cons]
  have h0 : 0 < c.rk := c.2
  obtain rfl : t = 0 := Multiset.eq_zero_of_forall_notMem fun d hd => by
    have := Multiset.single_le_sum (fun x _ => Nat.zero_le x) _ (Multiset.mem_map_of_mem CF.rk hd)
    have : 0 < d.rk := d.2
    omega
  obtain ⟨⟨n, P⟩, hn⟩ := c
  obtain rfl : n = 2 := by simpa using r
  exact ⟨P, rfl⟩
/-- The Galois representation of a weight-two isobaric sum of rank two over a CM field: attached to a cusp form, or a sum of two characters. -/
theorem isobaricGalois_holds : IsobaricGalois := by
  intro K _ _ l _ ι B uB rB iB sB
  by_cases h : ∀ c ∈ B, c.rk = 1
  · obtain ⟨π₁, π₂, rfl⟩ := two_characters h rB
    have co : ∀ w, π₁.parC w + π₂.parC w = {(1, 0), (-1, 0)} := fun w => by
      rw [← iB w, TotallyRealFunctoriality.coI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
    obtain ⟨r₁, a₁, b₁⟩ := character_galois ι π₁ fun w x hx => by
      have := (co w) ▸ Multiset.mem_add.2 (.inl hx); simpa using this
    obtain ⟨r₂, a₂, b₂⟩ := character_galois ι π₂ fun w x hx => by
      have := (co w) ▸ Multiset.mem_add.2 (.inr hx); simpa using this
    refine ⟨directSumWithCharacter r₁ r₂, isRep_directSumWithCharacter a₁ a₂, semisimple_of_eq_blockWithScalar
      (fun g _ => generic_directSumWithCharacter_val r₁ r₂ g) (AttachedGaloisRepresentation.semisimple_of_rank_one₂ _ _), fun w v hw s => ?_⟩
    have F := frobenius_polynomial_directSumWithCharacter (b₁ w v hw (s (cf π₁ one_pos) (by simp))) (b₂ w v hw (s (cf π₂ one_pos) (by simp)))
    rw [NormalizedHeckePolynomial, NormalizedHeckePolynomial, ← Multiset.prod_add, ← Multiset.map_add] at F
    have e : satI ({cf π₁ one_pos, cf π₂ one_pos} : Isob K) w = sat (π₁.loc w) + sat (π₂.loc w) := by
      rw [satI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
    rw [NormalizedHeckePolynomial, e]
    exact F
  · obtain ⟨P, rfl⟩ := one_cusp_form h rB
    obtain ⟨r, r1, r2, -, r3⟩ := SpectralExpansionConsequences.galW (spec_of TwistedTraceFormula.spec) K l ι 2 P two_pos
      (weight_and_duality P (uB _ (Multiset.mem_singleton_self _)) iB sB).1
    refine ⟨r, r1, r2, fun w v hw s => ?_⟩
    rw [satI, Multiset.singleton_bind]
    exact r3 w v hw (s _ (Multiset.mem_singleton_self _))
open SplitPlaceHeckeParameters in
/-- The Galois representations of definite unitary forms of rank two, from those of every rank, through the Jacquet-Langlands correspondence and base change to the CM field. -/
theorem g0_holds : G0 := by
  intro d l _ ι σ χ c p nd _
  obtain ⟨π, jl⟩ := QuaternionJacquetLanglands.gj d.F d.Q d.one_lt σ c nd
  have T : d.Tr σ χ π := ⟨c, p, nd, jl⟩
  obtain ⟨A, uA, rA, -, W, iA, -⟩ := TotallyRealModularity.bcX d.F d.K d.le π jl.1
  obtain ⟨r, r1, r2, r3⟩ := isobaricGalois_holds d.K l ι (twI χ A) (unit_twist T uA) ((rank_twist A).trans rA) (infinity_twist T iA) (satake_symm T uA W)
  have att : d.IsAttachedAtSphericalPlaces ι σ χ r := by
    refine ⟨r1, r2, fun P hP hl hD τ hτ s => ?_⟩
    have hw := UnitarySimilitudeShimura.FromSplitPrimes.split_of_dec d.base.iq d.base.le hP hD
    obtain ⟨s1, s2⟩ := baseChange_twist_spherical d T P hP (spl hw) hτ s uA W
    have F := r3 (d.placeUnder₈ P hP) ⟨P, hP, (PolarisedDeformation.pt d.K P hP).ov.symm⟩ (fun h => hl (by
      have h' : (l : 𝓞 d.K) ∈ (d.placeUnder₈ P hP).asIdeal := h
      rw [show (d.placeUnder₈ P hP).asIdeal = _ from (PolarisedDeformation.pt d.K P hP).ov.symm] at h'
      have h2 : algebraMap (𝓞 d.K) Zb (l : 𝓞 d.K) ∈ P := Ideal.mem_comap.1 h'
      rwa [map_natCast] at h2)) s1
    have q : GaloisComparison.qq d.K P = qw (d.placeUnder₈ P hP) := BaseChangeAndInduction.q_pt (d.x P hP)
    have e : UnitaryTraceFormula.NormalizedHeckePolynomial 2 (d.placeUnder₈ P hP) (satI (twI χ A) (d.placeUnder₈ P hP)) = d.hs τ := by
      rw [s2, UnitaryTraceFormula.NormalizedHeckePolynomial, CMQuaternionData.hs, q]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => ?_)
      have : ((SymplecticTransfer.qv (d.placeUnder₈ P hP) : ℂ)) ^ (((2 : ℕ) - 1 : ℂ) / 2) = ((√(qw (d.placeUnder₈ P hP)) : ℝ) : ℂ) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
        norm_num [SymplecticTransfer.qv, qw]
        rfl
      rw [this]
    rw [e] at F
    exact F
  exact ⟨r, att, polarised_of_attached c p att⟩
theorem galU_holds : UnitaryGaloisCompatibilityAwayFromL :=
  galoisRep_unitary_of_split_inert_dictionaries QuaternionJacquetLanglands.gj g0_holds M.locT M.inT
    (key QuaternionJacquetLanglands.U.uRes g0_holds M.locT M.aeS M.fld (M.upT QuaternionJacquetLanglands.ji))
end HilbertGaloisRepresentation.A
end
