import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SmoothingAverages
import Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.IsobaricSumOverCM
import Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.QuaternionicEigenform
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Main
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Functoriality.SmallRank.GaloisRepresentations.Crystallinity.DefiniteGroupCongruences
import Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
/-! ## References
* The reduction to a CM field by a twist follows D. Blasius and J. Rogawski, Motives for Hilbert modular forms, Invent. Math. 114 (1993), 55-87, section 4.
* The case of weight two in even degree: G. Chenevier and M. Harris, Construction of automorphic Galois representations II, Cambridge J. Math. 1 (2013); first proved by R. Taylor, Invent. Math. 98 (1989) (seen only as quoted).
* Forms on U(2) from forms on the quaternion algebra: J.-P. Labesse and J. Schwermer, arXiv 1812.03033; K. Hiraga and H. Saito, On L-packets for inner forms of SL_n, Mem. AMS (2012) (seen only as quoted).
* Patching: C. Sorensen, A patching lemma.
* Split places: D. Ramakrishnan, arXiv 1806.08429.
* Crystallinity: C. Skinner, Doc. Math. 14 (2009), 241-258. -/
open scoped NumberField Classical
open NumberField Filter Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicTensorProduct hiding Pl
open AutomorphicRepresentationsGL (Cusp Hecke)
open AutomorphicComparison (Rp GLv)
open QuaternionJacquetLanglands (Const FactorsThroughDet IsSplitPlaceComponent Res IsSplitPlaceEmbedding)
open UnitarySimilitudeShimura (KOs qw SplitE Over HasFrobeniusCharpoly)
noncomputable section
namespace UnitarySimilitudeShimura.E
/-- Two semisimple representations whose Frobenius traces agree at almost all places split over `E₀` are isomorphic; nothing is asked about ramification. -/
theorem iso_of_split_traces (k E₀ : Fld) [NumberField k] [IsCMField k] {N l : ℕ} [Fact l.Prime] (r r' : Rep N (Ol l)) (hb : Base k E₀)
    (hr : IsRep (Gal k) r) (hr' : IsRep (Gal k) r') (s : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r))
    (s' : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r')) (R : Finset (AdelicSymplecticBasics.Pl k))
    (hR : ∀ w ∉ R, SplitE E₀ w → ∀ v : Over k w, (l : Zb) ∉ v.P → ∀ φ, IsFrob k v.P φ → (gen r φ⁻¹).val.trace = (gen r' φ⁻¹).val.trace) :
    Iso (Gal k) (gen r) (gen r') := by
  obtain ⟨B, hB1, hB2, hB3⟩ := primes_of R {l}
  have hlB : l ∈ B := hB2 l (Finset.mem_singleton_self _) Fact.out
  have tr : ∀ g ∈ Gal k, (gen r g).val.trace = (gen r' g).val.trace := by
    intro g hg
    by_contra ne
    have h1 : ContinuousOn (fun g => (gen r g).val.trace) (Gal k) := continuous_id.matrix_trace.comp_continuousOn hr.2
    have h2 : ContinuousOn (fun g => (gen r' g).val.trace) (Gal k) := continuous_id.matrix_trace.comp_continuousOn hr'.2
    have o := (isOpen_Gal k).mem_nhds hg
    have := ((h1 g hg).continuousAt o).ne_iff_eventually_ne ((h2 g hg).continuousAt o) |>.1 ne
    have c : ContinuousAt (fun x : G => x * g) 1 := by fun_prop
    have := c.tendsto (by rwa [one_mul])
    obtain ⟨Nn, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
    have := hN
    obtain ⟨M, fdM, hkM, hM⟩ := CharactersWithLocalConditions.exists_normal (k ⊔ Nn)
    obtain ⟨P, hP, hB, hsp, φ, hφ, hφg⟩ := chebotarev_degreeOne_split hb (inv_mem hg) M (le_sup_left.trans hkM) hM B hB1
    have h3 := hs (Gal_anti (le_sup_right.trans hkM) hφg)
    simp only [Set.mem_preimage, inv_mul_cancel_right, Set.mem_ofPred_eq] at h3
    exact h3 (hR (placeUnderMaximalIdeal₃ k P) (hB3 P hB) hsp ⟨P, hP, rfl⟩ (hB l hlB) φ hφ)
  have hh : ∀ ρ : Rep N (Ol l), IsRep (Gal k) ρ → IsHom (Gal k) (gen ρ) := fun ρ h a ha b hb => by simp [gen, h.1 a ha b hb]
  obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauer_nesbitt_semisimple₂ (ρ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH (hh r hr)) (ρ' := AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH (hh r' hr'))
    (fun U hU => (s U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (fun U hU => (s' U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (funext fun g => tr g g.2)
  exact ⟨X, fun g hg => by rw [eq_mul_inv_iff_mul_eq]; exact Units.ext (hX ⟨g, hg⟩).symm⟩
end UnitarySimilitudeShimura.E
namespace HilbertGaloisRepresentation.A
open SplitPlaceHeckeParameters
variable {d : CMQuaternionData}
theorem heckePolynomial_eq' {P : Ideal Zb} {hP : P.IsMaximal} (s : Multiset ℂ) :
    UnitaryTraceFormula.NormalizedHeckePolynomial 2 (d.placeUnder₈ P hP) s = (s.map fun z : ℂ => X - Polynomial.C (((√(GaloisComparison.qq d.K P) : ℝ) : ℂ) * z)).prod := by
  have q : GaloisComparison.qq d.K P = qw (d.placeUnder₈ P hP) :=
    congrArg (fun I : Ideal (𝓞 d.K) => Nat.card (𝓞 d.K ⧸ I)) (PolarisedDeformation.pt d.K P hP).ov
  rw [UnitaryTraceFormula.NormalizedHeckePolynomial, q]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => ?_)
  have : ((SymplecticTransfer.qv (d.placeUnder₈ P hP) : ℂ)) ^ (((2 : ℕ) - 1 : ℂ) / 2) = ((√(qw (d.placeUnder₈ P hP)) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    norm_num [SymplecticTransfer.qv, qw]
    rfl
  rw [this]
theorem heckePolynomial_eq {P : Ideal Zb} {hP : P.IsMaximal} (τ : Rp (GLv (Fin 2) (d.placeUnder₈ P hP))) :
    UnitaryTraceFormula.NormalizedHeckePolynomial 2 (d.placeUnder₈ P hP) (sat τ) = d.hs τ := heckePolynomial_eq' _
/-- The Galois representations of definite unitary forms of rank two are crystalline above l, because those of every rank are. -/
theorem crisU_holds : UnitaryGaloisRepCrystalline := by
  intro d l _ ι U f α R r _ e nd hr irr hF _ w i v hw hA hl
  have kit := M.auxiliaryStatements_hold d
  obtain ⟨σ, χ, c, p, ns, g, hg, eg⟩ := quaternionic_eigenform e nd
  obtain ⟨π, jl⟩ := QuaternionJacquetLanglands.gj d.F d.Q d.one_lt σ c ns
  have T : d.Tr σ χ π := ⟨c, p, ns, jl⟩
  obtain ⟨A, uA, rA, -, W, iA, -⟩ := TotallyRealModularity.bcX d.F d.K d.le π jl.1
  have uB := unit_twist T uA
  have iB := infinity_twist T iA
  have sB := satake_symm T uA W
  have rB := (rank_twist (χ := χ) A).trans rA
  -- the isobaric sum `twI χ A` at the places of maximal level split over `E₀`
  have loc : ∀ (w : Pl d.K) (i) (v : Over d.K w), SplitE d.E₀ w → d.At U i (KOs w 2) → SphI (twI χ A) w ∧
      UnitaryTraceFormula.NormalizedHeckePolynomial 2 w (satI (twI χ A) w) = ∏ a, (X - Polynomial.C (α w a)) := by
    intro w i v hw hA
    obtain ⟨P, hP, hv⟩ := v
    obtain rfl : d.placeUnder₈ P hP = w := IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt d.K P hP).ov.trans hv.symm)
    obtain ⟨τ, hτ, s, h⟩ := component_of_level c p eg hg hw hA
    obtain ⟨s1, s2⟩ := baseChange_twist_spherical d T P hP (spl hw) hτ s uA W
    exact ⟨s1, by rw [s2, heckePolynomial_eq, hs_eq h]⟩
  obtain ⟨r', h1, h2, h3⟩ := isobaricGalois_holds d.K l ι (twI χ A) uB rB iB sB
  have ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal d.K) (gen r) := fun V hV => by
    rcases TensorProductLifting.irr_gen irr V hV with h | h
    · exact ⟨⊤, fun _ _ _ _ => trivial, h ▸ isCompl_bot_top⟩
    · exact ⟨⊥, fun g _ v hv => by rw [(Submodule.mem_bot _).1 hv, Matrix.mulVec_zero]; exact zero_mem _, h ▸ isCompl_top_bot⟩
  -- the gap: split places determine the representation
  have iso : Iso (Gal d.K) (gen r) (gen r') := by
    have g1 := kit.good U e.oc
    rw [Filter.Eventually, Filter.mem_cofinite] at g1
    refine UnitarySimilitudeShimura.E.iso_of_split_traces d.K d.E₀ r r' d.base hr h1 ss h2 (R ∪ g1.toFinset) fun w hw hs v hlv φ hφ => ?_
    rw [Finset.mem_union, not_or] at hw
    have g2 := not_not.1 fun h => hw.2 (g1.mem_toFinset.2 h)
    obtain ⟨i, hi, -⟩ := kit.inc w (spl hs)
    have hA := g2 i (spl hs) hi
    obtain ⟨s1, s2⟩ := loc w i v hs hA
    have F := (h3 w v (fun h => hlv ((UnitarySimilitudeShimura.Cg.nat_over v l).1 h)) s1).2 φ hφ
    rw [s2] at F
    refine ι.injective ((hF w i v hw.1 hs hA hlv φ hφ).1.trans ?_)
    have t := congrArg (fun q : ℂ[X] => -q.nextCoeff) F
    simp only [Polynomial.nextCoeff_map ι.toRingHom.injective, Fin.prod_univ_two] at t
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff, map_neg]
    refine Eq.trans ?_ t.symm
    have m : ((X - Polynomial.C (α w 0)) * (X - Polynomial.C (α w 1)) : ℂ[X]).nextCoeff = -α w 0 + -α w 1 := by
      rw [(monic_X_sub_C _).nextCoeff_mul (monic_X_sub_C _), nextCoeff_X_sub_C, nextCoeff_X_sub_C]
    rw [m]; ring
  have F : ∀ (w : Pl d.K) (v : Over d.K w), w ∉ UnitaryTraceFormula.ovP d.K l → SphI (twI χ A) w →
      HasFrobeniusCharpoly ι d.K v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial 2 w (satI (twI χ A) w)) :=
    fun w v a b => UnitaryTraceFormula.HeckePolynomialLimits.frob_iso ι iso (h3 w v a b)
  obtain ⟨P, hP⟩ : ∃ P : Cusp d.K (Fin 2), twI χ A = {cf P two_pos} := by
    have g1 := kit.good U e.oc
    rw [Filter.Eventually, Filter.mem_cofinite] at g1
    obtain ⟨B, hB1, hB2, hB3⟩ := UnitarySimilitudeShimura.E.primes_of (k := d.K) g1.toFinset {l}
    refine TotallyRealModularity.cuspCMOf TotallyRealModularity.chebotarevDegreeOne_holds l d.K ι (twI χ A) r uB rB iB hr irr ⟨B, fun P hP off dec => ?_⟩
    have off' : ∀ p ∈ B, (p : Zb) ∉ P := fun p hp => off p hp (hB1 p hp)
    have hs : SplitE d.E₀ (d.placeUnder₈ P hP) := UnitarySimilitudeShimura.FromSplitPrimes.split_of_dec d.base.iq d.base.le hP (dec.trans (Gal_anti d.base.le))
    have g2 := not_not.1 fun h => hB3 P off' (g1.mem_toFinset.2 h)
    obtain ⟨i, hi, -⟩ := kit.inc _ (spl hs)
    let v : Over d.K (d.placeUnder₈ P hP) := ⟨P, hP, (PolarisedDeformation.pt d.K P hP).ov.symm⟩
    have F1 := F (d.placeUnder₈ P hP) v (fun h => off' l (hB2 l (Finset.mem_singleton_self _) Fact.out) ((UnitarySimilitudeShimura.Cg.nat_over v l).1 h))
      (loc _ i v hs (g2 i (spl hs) hi)).1
    have q : TotallyRealModularity.hs (GaloisComparison.qq d.K P) (TotallyRealModularity.sI (twI χ A) P hP) =
        UnitaryTraceFormula.NormalizedHeckePolynomial 2 (d.placeUnder₈ P hP) (satI (twI χ A) (d.placeUnder₈ P hP)) := (heckePolynomial_eq' _).symm
    rw [← q] at F1
    exact F1
  rw [hP] at uB iB sB F loc
  obtain ⟨rg, wt⟩ := weight_and_duality P (uB _ (Multiset.mem_singleton_self _)) iB sB
  have sphP : ∀ w, SphI ({cf P two_pos} : Isob d.K) w ↔ (P.loc w).Sph := fun w =>
    ⟨fun h => h _ (Multiset.mem_singleton_self _), fun h π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact h⟩
  have satP : ∀ w, satI ({cf P two_pos} : Isob d.K) w = sat (P.loc w) := fun w => by rw [satI, Multiset.singleton_bind]
  refine Crystallinity.CrystallineDefiniteCongruences.box_of (AutomorphyLifting.E.crAll (AutomorphyLifting.E.inp (UnitaryTraceFormula.spec_of TwistedTraceFormula.spec)) d.K l ι 1 P r one_pos rg wt hr irr ?_ w v ((UnitarySimilitudeShimura.Cg.nat_over v l).2 hl) ((sphP w).1 (loc w i v hw hA).1))
  have a1 : ∀ᶠ w in cofinite, w ∉ UnitaryTraceFormula.ovP d.K l := (UnitarySimilitudeShimura.E.finite_over _ Fact.out).compl_mem_cofinite
  have a2 : ∀ᶠ w in cofinite, (P.loc w).Sph := BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P
  filter_upwards [a1, a2] with w b1 b2 v
  rw [← satP]
  exact F w v b1 ((sphP w).2 b2)
end HilbertGaloisRepresentation.A
end
