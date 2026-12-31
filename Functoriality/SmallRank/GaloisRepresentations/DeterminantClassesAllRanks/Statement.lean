import Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CurveStepStatement
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.GeometricClass
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.DeterminantClassAllRanks
open PolarisedDeformation DworkFamily DworkFamily.F

def LocalMonodromyUnipotentDetTrace (N n l : ℕ) [Fact l.Prime] (rhob : DworkFamily.GK → GL (Fin n) (kl l)) : Prop :=
  ∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : DworkFamily.GK), t0 ^ N = 1 → MoretBaillyTheory.DecOn p g Set.univ id → g DworkFamily.tt = DworkFamily.tt →
    (rhob g).val.trace = (n : kl l) ∧ (rhob g).val.det = 1

def GeometricDetClassTrivialAnyRank : Prop := ∀ (N n u p f' : ℕ) [Fact p.Prime] (jp : Qb →+* Ql p) (Jp : Jac p jp) (Fp : Fam N n u p jp Jp)
  (Xp : GL (Fin n) (kl p)), IsDworkParameterAnyRank N n u → ¬ p ∣ N → Nat.Coprime n N → n < p → 0 < f' → p ^ f' ≡ 1 [MOD N] →
  (Even n → LocalMonodromyUnipotentDetTrace N n p Fp.rhob) →
  (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, M.HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹))) →
  ∀ g, Geo g → ∀ c : (kl p)ˣ, M.HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹)) →
    ∃ a : kl p, a ^ (p ^ f') = a ∧ a ^ n = (c • (Xp * Fp.rhob g * Xp⁻¹)).val.det
end DworkFamily.DeterminantClassAllRanks
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.SquareZeroTraceDet

variable {K : Type*} [Field K] {n : ℕ}

theorem trace_of_sq {A : Matrix (Fin n) (Fin n) K} (h : (A - 1) ^ 2 = 0) : A.trace = (n : K) := by
  have h0 : (A - 1).trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, h⟩).eq_zero
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, sub_eq_zero] at h0
  exact h0

theorem det_of_sq {A : Matrix (Fin n) (Fin n) K} (h : (A - 1) ^ 2 = 0) : A.det = 1 := by
  have hN : IsNilpotent (1 - A) := ⟨2, by rw [← neg_sub A 1, neg_sq, h]⟩
  have hc : (1 - A).charpoly = Polynomial.X ^ n := by
    have := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hN).eq_zero
    rw [Fintype.card_fin, sub_eq_zero] at this
    exact this
  have he := Matrix.eval_charpoly (1 - A) (1 : K)
  rw [hc] at he
  simpa using he.symm

end DworkFamily.DworkPicardLefschetz.SquareZeroTraceDet

namespace DworkFamily.DworkPicardLefschetz

theorem trace_det_of_picardLefschetz_unipotent {N n l : ℕ} [Fact l.Prime] {rhob : DworkFamily.GK → GL (Fin n) (kl l)} (h : DworkFamily.DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l rhob) :
    DworkFamily.DeterminantClassAllRanks.LocalMonodromyUnipotentDetTrace N n l rhob := fun t0 p g h1 h2 h3 =>
  have h2' := (h t0 p g h1 h2 h3).2
  ⟨SquareZeroTraceDet.trace_of_sq h2', SquareZeroTraceDet.det_of_sq h2'⟩

end DworkFamily.DworkPicardLefschetz

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField
open DworkFamily DworkFamily.M DworkFamily.M.MonodromyTraceIdentity DworkFamily.Q.GeometricDetClass

noncomputable section
namespace DworkFamily.DeterminantClassAllRanks.GeometricDetClassAnyRank

theorem memPowersMod_one {N n u : ℕ} (hpar : IsDworkParameterAnyRank N n u) : MemPowersMod N n u 1 := ⟨0, hpar.np.pos, by simp⟩

theorem om_one_of_mem_Gal_cyc {N n u : ℕ} (hpar : IsDworkParameterAnyRank N n u) {σ : G} (hσ : σ ∈ Gal (cyc N)) : ActsOnRootsOfUnityByPow N σ 1 := fun z hz => by
  haveI : Fact (1 < N) := ⟨by have := hpar.three; omega⟩
  rw [ZMod.val_one, pow_one]
  exact fix_root hσ hz

theorem inG0_of_Gm {N n u : ℕ} (hpar : IsDworkParameterAnyRank N n u) {g : GK} (hg : IsOverCyclotomicGalois N g) : ScalesParameterByRootOfUnity N n u g := by
  obtain ⟨σ, hσ, ho, z, hz, ht⟩ := hg
  exact ⟨σ, 1, z, ho, memPowersMod_one hpar, om_one_of_mem_Gal_cyc hpar hσ, hz, ht⟩

theorem character_trivial_on_geometric {A : Type} [CommGroup A] {N n : ℕ} {L : GK → A} (hL : IsOpenMultiplicativeFunction N L) (hn : Odd n)
    (hN : Odd N) (hnN : Nat.Coprime n N)
    (hun : ∀ (a : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ a), a ^ N ≠ 1 → ∀ h, Geo h → (∀ z, h z ∈ p.O ↔ z ∈ p.O) → L h = 1)
    (hexp : ∀ g, Geo g → L g ^ n = 1) : ∀ g, Geo g → L g = 1 := by
  have hN0 : 0 < N := hN.pos
  have : NeZero N := ⟨hN0.ne'⟩
  obtain ⟨M, y, hM, hy, hfix⟩ := exists_kummer_roots_character_eq_one kummer_covers_holds hL (nthRootsFinset N (1 : Qb)) (fun a p ha h hh hs =>
    hun a p (fun h1 => ha ((mem_nthRootsFinset hN0 _).2 h1)) h hh hs)
  intro g hg
  by_contra hne
  have hord1 : orderOf (L g) ≠ 1 := fun h => hne (orderOf_eq_one_iff.1 h)
  have hl : (orderOf (L g)).minFac.Prime := Nat.minFac_prime hord1
  have hlo : (orderOf (L g)).minFac ∣ orderOf (L g) := Nat.minFac_dvd _
  have hln : (orderOf (L g)).minFac ∣ n := hlo.trans (orderOf_dvd_of_pow_eq_one (hexp g hg))
  have hl2 : (orderOf (L g)).minFac ≠ 2 := fun h => hn.not_two_dvd_nat (h ▸ hln)
  have hlN : ¬ (orderOf (L g)).minFac ∣ N := fun h => Nat.not_coprime_of_dvd_of_dvd hl.one_lt hln h hnN
  obtain ⟨s, b, hs, hb, hb1⟩ := root_exists (M := M) hl hl2 hN hlN hM
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨h, ho, ht1, -, -⟩ := exists_decomposition_elt_scaling p0 s 1 one_ne_zero (by simp)
  have ht : h tt = tt := by rw [ht1, constant_one₃, one_mul]
  have hh : IsOverCyclotomicGalois N h := ⟨s, hs, ho, 1, one_pow _, ht1⟩
  have hcg := geo_conj hg ho ht
  have hpg := Geo_pow hg b
  have hw : Geo ((g ^ b)⁻¹ * (h * g * h⁻¹)) := Geo_mul (Geo_inv hpg) hcg
  have hL1 : L ((g ^ b)⁻¹ * (h * g * h⁻¹)) = 1 := by
    refine hfix _ hw fun a ha => ?_
    have ha1 : a ^ N = 1 := (mem_nthRootsFinset hN0 _).1 ha
    have hya := hy a ha
    have hy0 : y a ≠ 0 := fun h0 => (root_facts hM hya).1 (h0 ▸ isAlgebraic_zero)
    have hf : h (tt - algebraMap Qb Kb a) = tt - algebraMap Qb Kb a := by
      rw [map_sub, ht]
      show _ - h (kc a) = _
      rw [ho, fix_root hs ha1]
      rfl
    have hgf : g (tt - algebraMap Qb Kb a) = tt - algebraMap Qb Kb a := by
      rw [map_sub, hg.2]
      show _ - g (kc a) = _
      rw [hg.1]
      rfl
    show (g ^ b).symm ((h * g * h⁻¹) (y a)) = y a
    rw [conj_apply hM hg ho hb hya hf hgf hy0, RingEquiv.symm_apply_eq]
  rw [hL.mul _ _ (Gm_inv (Geo_gm hpg)) (Geo_gm hcg), hL.inv (Geo_gm hpg), hL.pow (Geo_gm hg),
    hL.conj hh (Geo_gm hg)] at hL1
  have hxb : L g ^ b = L g ^ 1 := by
    rw [pow_one]
    exact (inv_mul_eq_one.1 hL1)
  exact hb1 ((pow_eq_pow_iff_modEq.1 hxb).of_dvd hlo)

section
variable {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp} (Fp : Fam N n u p jp Jp)

include Fp in
theorem rhob_one_of_parX (hpar : IsDworkParameterAnyRank N n u) : Fp.rhob 1 = 1 := by
  have := Fp.mul 1 1 (inG0_of_Gm hpar (Gm_one N)) (inG0_of_Gm hpar (Gm_one N))
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

include Fp in
theorem rhob_eq_one_of_geo_of_stabilizes (hpar : IsDworkParameterAnyRank N n u) (a : Qb) (p' : MoretBaillyTheory.PlaceOverPoint₂ a) (ha : a ^ N ≠ 1) (h : GK) (hh : Geo h)
    (hs : ∀ z, h z ∈ p'.O ↔ z ∈ p'.O) : Fp.rhob h = 1 := by
  have hN0 : 0 < N := by have := hpar.three; omega
  have hG0 := inG0_of_Gm hpar (Geo_gm (N := N) hh)
  have hd : MoretBaillyTheory.DecOn p' h Set.univ (1 : G) := ⟨hs, fun x _ => hh.1 x⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · obtain ⟨X, hX⟩ := Fp.spec0 p'
    have hv : Fp.V0 1 1 = 1 := by
      have := Fp.v0mul 1 1 1 1 (one_mem _) (one_mem _) (one_pow _) (one_pow _)
      rw [mul_one (1 : G), map_one, mul_one] at this
      exact mul_eq_left.1 this.symm
    rw [hX h 1 1 hG0 hd (by rw [hh.2, constant_one₃, one_mul]), hv, reductionGL_one, mul_one, mul_inv_cancel]
  · obtain ⟨X, hX⟩ := Fp.spec a p' ha0 ha
    have hfd := fd_K0 hN0 n u
    have hfd2 : FiniteDimensional ℚ ℚ⟮(a ^ N)⁻¹⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    have hrep := Fp.rep (K0 N n u ⊔ ℚ⟮(a ^ N)⁻¹⟯) (a ^ N)⁻¹ 1 inferInstance le_sup_left
      ((le_sup_right : ℚ⟮(a ^ N)⁻¹⟯ ≤ _) (mem_adjoin_simple_self ℚ _)) (one_mem _)
      (inv_ne_zero (pow_ne_zero _ ha0))
      (by rw [one_pow]; exact fun h => ha (inv_eq_one.1 h.symm))
    have h1 : Fp.R (a ^ N)⁻¹ 1 1 = 1 := by
      have := hrep.1 1 (one_mem _) 1 (one_mem _)
      rw [mul_one] at this
      exact mul_eq_left.1 this.symm
    have h2 : red (Fp.R (a ^ N)⁻¹ 1) 1 = 1 := by
      show Matrix.GeneralLinearGroup.map _ (Fp.R (a ^ N)⁻¹ 1 1) = 1
      rw [h1, map_one]
    rw [hX h 1 hG0 hd, h2, mul_one, mul_inv_cancel]
end
end DworkFamily.DeterminantClassAllRanks.GeometricDetClassAnyRank

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField
open DworkFamily DworkFamily.M DworkFamily.M.MonodromyTraceIdentity DworkFamily.Q.GeometricDetClass

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase.UnipotentDetClass

theorem class_eq_one_of_trace_eq_of_det_eq_one {K : Type} [Field K] {n p f : ℕ} [Fact p.Prime] [CharP K p] (hn0 : 0 < n) (hnp : ¬ p ∣ n)
    {c : Kˣ} {A : GL (Fin n) K} (h : DworkFamily.M.HasFrobeniusFixedEntries (p ^ f) (c • A)) (htr : A.val.trace = (n : K))
    (hdet : A.val.det = 1) : cl (p ^ f) A = 1 := by
  have : ExpChar K p := ExpChar.prime Fact.out
  have hnK : (n : K) ≠ 0 := fun h0 => hnp ((CharP.cast_eq_zero_iff K p n).1 h0)
  have ht : (c • A).val.trace = (c : K) * n := by
    rw [smul_val, Matrix.trace_smul, htr, smul_eq_mul]
  have hq : ((c • A).val.trace) ^ (p ^ f) = (c • A).val.trace := by
    rw [Matrix.trace, ← iterateFrobenius_def, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, iterateFrobenius_def]
    exact h i i
  have hnq : (n : K) ^ (p ^ f) = n := by
    rw [← iterateFrobenius_def, map_natCast]
  rw [ht, mul_pow, hnq] at hq
  have hc : (c : K) ^ (p ^ f) = c := mul_right_cancel₀ hnK hq
  rw [cl_eq hn0 h, QuotientGroup.eq_one_iff]
  refine ⟨c, Units.ext (by rw [Units.val_pow_eq_pow_val, hc]), ?_⟩
  rw [dU_smul_eq_pow_mul, show dU A = 1 from Units.ext (by rw [coe_detUnit, hdet]; rfl), mul_one]

end DworkFamily.FontaineMazurCoprimeCase.UnipotentDetClass

namespace DworkFamily.FontaineMazurCoprimeCase
open DworkFamily.DeterminantClassAllRanks DworkFamily.DeterminantClassAllRanks.GeometricDetClassAnyRank UnipotentDetClass

def GeometricDetClassTrivialCoprime : Prop := ∀ (N n u p f' : ℕ) [Fact p.Prime] (jp : Qb →+* Ql p) (Jp : Jac p jp) (Fp : Fam N n u p jp Jp)
  (Xp : GL (Fin n) (kl p)), IsDworkParameterAnyRank N n u → ¬ p ∣ N → Nat.Coprime n N → ¬ p ∣ n → 0 < f' → p ^ f' ≡ 1 [MOD N] →
  (Even n → LocalMonodromyUnipotentDetTrace N n p Fp.rhob) →
  (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, M.HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹))) →
  ∀ g, Geo g → ∀ c : (kl p)ˣ, M.HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹)) →
    ∃ a : kl p, a ^ (p ^ f') = a ∧ a ^ n = (c • (Xp * Fp.rhob g * Xp⁻¹)).val.det

theorem geometric_detClass_trivial_coprime : GeometricDetClassTrivialCoprime := by
  intro N n u p f' _ jp Jp Fp Xp hpar _ hnN hnp _ _ hPL hrat g hg c hc
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have hn0 : 0 < n := hpar.np.pos
  have hodd := hpar.odd
  have hpr : ∀ g, ScalesParameterByRootOfUnity N n u g → IsProjectivelyRational (p ^ f') (Xp * Fp.rhob g * Xp⁻¹) := hrat
  let L : GK → (kl p)ˣ ⧸ Pw (kl p) n (p ^ f') := fun g => cl (p ^ f') (Xp * Fp.rhob g * Xp⁻¹)
  have hL : IsOpenMultiplicativeFunction N L := by
    refine ⟨fun g h hg hh => ?_, ?_⟩
    · have h1 := inG0_of_Gm hpar hg
      have h2 := inG0_of_Gm hpar hh
      show cl _ _ = cl _ _ * cl _ _
      rw [Fp.mul _ _ h1 h2, conj_mul_eq_conj_mul_conj, cl_mul hn0 (hpr _ h1) (hpr _ h2)]
    · obtain ⟨S, hS⟩ := Fp.cont
      refine ⟨S, fun g hg hf => ?_⟩
      show cl _ _ = 1
      rw [hS g 1 (inG0_of_Gm hpar hg) (inG0_of_Gm hpar (Gm_one N)) hf, rhob_one_of_parX Fp hpar, mul_one, mul_inv_cancel,
        cl_one hn0]
  have hine : ∀ (a : Qb) (p' : MoretBaillyTheory.PlaceOverPoint₂ a), a ^ N ≠ 1 → ∀ h, Geo h → (∀ z, h z ∈ p'.O ↔ z ∈ p'.O) → L h = 1 :=
    fun a p' ha h hh hs => by
      show cl _ _ = 1
      rw [rhob_eq_one_of_geo_of_stabilizes Fp hpar a p' ha h hh hs, mul_one, mul_inv_cancel, cl_one hn0]
  have h1 : L g = 1 := by
    rcases Nat.even_or_odd n with he | ho
    · have hun : ∀ (a : Qb) (p' : MoretBaillyTheory.PlaceOverPoint₂ a), a ∉ (∅ : Finset Qb) → ∀ h, Geo h →
          (∀ z, h z ∈ p'.O ↔ z ∈ p'.O) → L h = 1 := fun a p' _ h hh hs => by
        by_cases ha : a ^ N = 1
        · obtain ⟨c', hc'⟩ := hrat h (inG0_of_Gm hpar (Geo_gm hh))
          obtain ⟨htr, hdet⟩ := hPL he a p' h ha ⟨hs, fun x _ => hh.1 x⟩ hh.2
          refine class_eq_one_of_trace_eq_of_det_eq_one hn0 hnp hc' ?_ ?_
          · rw [Units.val_mul, Units.val_mul]
            rw [← htr]
            exact Matrix.trace_units_conj Xp _
          · rw [Units.val_mul, Units.val_mul, ← hdet]
            exact Matrix.det_units_conj Xp _
        · exact hine a p' ha h hh hs
      obtain ⟨M, y, -, -, hfix⟩ := exists_kummer_roots_character_eq_one kummer_covers_holds hL ∅ hun
      exact hfix g hg (by simp)
    · exact character_trivial_on_geometric hL ho hodd hnN hine
        (fun g hg => cl_pow hn0 (hpr _ (inG0_of_Gm hpar (Geo_gm hg)))) g hg
  exact cl_triv hn0 hc h1
end DworkFamily.FontaineMazurCoprimeCase

end
end
