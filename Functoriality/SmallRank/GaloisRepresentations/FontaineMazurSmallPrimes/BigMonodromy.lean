import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.BrauerNesbitt
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.Main
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkTraceIdentitySmallPrimes
open DworkFamily.M DworkFamily.DworkMonodromyAllRanks DworkFamily.FontaineMazurCoprimeCase DworkFamily.M.DworkMonodromyPermutation DworkFamily.DworkMonodromyAllRanks.BlockDiagonalMonodromy DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups DworkFamily.DworkMonodromyAllRanks.ModulusParameterMonotone DworkFamily.F.BigMonodromyFqLemmas

def DworkBlockExclusionSmallPrime : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] [NeZero n] (j : Qb →+* Ql p) (J : Jac p j)
  (F : Fam N n u p j J) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)) (H : AddSubgroup (Fin n)),
  IsDworkParameterAnyRank N n u → ¬ p ∣ 2 * N → ¬ (p - 1) ∣ n → DworkPicardLefschetz.PLr N n p F.rhob → IsAdaptedBasisAtZero F p0 X0 → H ≠ ⊤ →
  (∀ g, ScalesParameterByRootOfUnity N n u g → Q.BlockP H (X0⁻¹ * F.rhob g * X0)) → False

theorem dworkBlockExclusionSmallPrime_of (aff : AffineLineSimplyConnected) (ca : InertiaFixesBlocks) (tv : BlockDiagonalMonodromyCriterion) (c1 : DworkMonodromyCaseOneTrivialInertia) : DworkBlockExclusionSmallPrime := by
  intro N n u p _ _ j J F p0 X0 H P hp hd2 hPL hA hH hB
  have hpN : ¬ p ∣ N := fun h => hp (Dvd.dvd.mul_left h 2)
  by_cases hex : ∃ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 ∧ IsGeometricInertiaAt q g ∧
      ∃ i i' : Fin n, (X0⁻¹ * F.rhob g * X0).val i i' ≠ 0 ∧ i - i' ∉ H
  · obtain ⟨t0, q, g, h1, h2, h3⟩ := hex
    exact ca N n u p j J F p0 X0 H P hpN hPL hA hB t0 q g h1 h2 h3
  have hbd : ∀ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 → IsGeometricInertiaAt q g → IsCosetBlockDiagonal H (mm F X0 g) :=
    fun t0 q g h1 h2 i i' hne => by
      by_contra hi
      exact hex ⟨t0, q, g, h1, h2, i, i', hne, hi⟩
  have hGb := geo_bd aff P F X0 H hB hbd
  have hC := tv N n u p j J F p0 X0 H P hpN hPL hA hH hB fun g hg ho => over_bd P F hA hGb hg ho
  have hD := geo_mem aff P F X0 ⊥ (fun g _ b hb => by
      rw [Subgroup.mem_bot] at hb ⊢
      rw [hb, mul_one, mul_inv_cancel])
    (fun t0 q g h1 h2 => by
      rw [Subgroup.mem_bot]
      show X0⁻¹ * F.rhob g * X0 = 1
      rw [hC t0 q g h1 h2, mul_one, inv_mul_cancel])
  refine c1 N n u p j J F p0 X0 P hp hd2 hA (fun g hg i i' hi => ?_) hC
  have e : X0⁻¹ * F.rhob g * X0 = 1 := Subgroup.mem_bot.1 (hD g hg)
  rw [e]
  exact Matrix.one_apply_ne hi

theorem dworkBigImageSmallPrimeStrong_of_blockExclusion (gt : MonodromyContainsSpecialLinear) (blk : DworkBlockExclusionSmallPrime) : DworkBigImageSmallPrimeStrong := by
  intro n hn
  obtain ⟨J₀, hJ₀⟩ := gt n hn
  refine ⟨max J₀ (8 * n + 8), ?_⟩
  intro N u p f e _ j J F P hPL braidPermutation₂ hnN hf hpN h2n hd2 hc1 hc2
  have : NeZero n := ⟨by omega⟩
  have hpp : p.Prime := Fact.out
  have hpN' := not_dvd' hpp hf hpN
  have hp2 : ¬ p ∣ 2 * N := fun h => by
    rcases (hpp.dvd_mul).1 h with h | h
    · exact h2n (Dvd.dvd.mul_right h n)
    · exact hpN' h
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨X0, hX0⟩ := F.spec0 p0
  have h0 : IsAdaptedBasisAtZero F p0 X0 := hX0
  obtain ⟨s0, z, ζ, hs0, hz, hr, hζ, hx⟩ := ex_xN P F h0 hpN'
  obtain ⟨s1, hs1, hφ⟩ := ex_phi P F h0 hz.pow_eq_one P.np.one_lt
  rw [← hr] at hφ
  have hnorm : ∀ g ∈ (rr P F X0).range, ∀ h ∈ (DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0),
      g * h * g⁻¹ ∈ (DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b * a⁻¹, (ge_normal P).conj_mem b hb a, by simp⟩
  have hsup : (rr P F X0).range ≤
      (DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0) ⊔ (PlaceDecompositionGroup₄ N n u P p0).map (rr P F X0) := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨s, hs, h, hh, rfl⟩ := g0_split P p0 g
    rw [map_mul, sup_comm]
    exact Subgroup.mul_mem_sup ⟨s, hs, rfl⟩ ⟨h, hh, rfl⟩
  have htr : ∀ g ∈ (rr P F X0).range, g.val.trace ^ (p ^ f) = g.val.trace := by
    rintro _ ⟨g, rfl⟩
    have e1 : (rr P F X0 g).val.trace = (F.rhob g.1).val.trace := by
      rw [conjResidualRep_apply₂, Units.val_mul, Units.val_mul]
      exact Matrix.trace_units_conj' X0 _
    rw [e1]
    exact F.ratG g.1 g.2 f hpN
  have main := hJ₀ p f N u e (kl p) (rr P F X0).range ((DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0))
    ((PlaceDecompositionGroup₄ N n u P p0).map (rr P F X0)) (rr P F X0 s0) (rr P F X0 s1) ζ hpp hf fo (fin_range P F X0)
    (by rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩) hnorm (by rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩) (t_solv P F h0)
    hsup hζ P.ord P.unit1 (Prm_of_le braidPermutation₂ (le_max_left _ _)) hnN hc1 hc2 hx ⟨_, rfl⟩ ⟨_, rfl⟩ hφ htr
  rcases main with ⟨H, hH, hb⟩ | ⟨X, f', hf0, hfd, hpe', h1, h2⟩
  · exact (blk N n u p j J F p0 X0 H P hp2 hd2 hPL h0 hH fun g hg => hb _ ⟨⟨g, hg⟩, rfl⟩).elim
  · refine ⟨X * X0⁻¹, f', hf0, hfd, hpe', fun h hrat hdet => ?_, fun g hg => ?_⟩
    · obtain ⟨b, hb, e1⟩ := h1 h hrat hdet
      refine ⟨b.1, hb, ?_⟩
      rw [conjResidualRep_apply₂] at e1
      have e2 : F.rhob b.1 = X0 * (X0⁻¹ * F.rhob b.1 * X0) * X0⁻¹ := by group
      rw [e2, e1]
      group
    · obtain ⟨c, hc⟩ := h2 _ ⟨⟨g, hg⟩, rfl⟩
      refine ⟨c, ?_⟩
      have e1 : X * rr P F X0 ⟨g, hg⟩ * X⁻¹ = X * X0⁻¹ * F.rhob g * (X * X0⁻¹)⁻¹ := by
        rw [conjResidualRep_apply₂]; group
      rw [← e1]
      exact hc

theorem bigImageSmallPrime_of_case_one (ci : DworkMonodromyCaseOneTrivialInertia) : DworkBigImageSmallPrimeStrong := dworkBigImageSmallPrimeStrong_of_blockExclusion gtX (dworkBlockExclusionSmallPrime_of affineLineSimplyConnected_holds inertiaFixesBlocks_holds blockDiagonalMonodromyCriterion_holds ci)

end DworkFamily.DworkTraceIdentitySmallPrimes

end
end
