import Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineLogarithm
section
open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.ART PerfectRingCohomology.CrystallineLiftingDimension Matrix
noncomputable section
namespace TotallyRealModularity.H.qa
variable {p : ℕ} [Fact p.Prime]
section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem frob (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] : ∃ f, 0 < f ∧ ∀ r ∈ K0 A K, (fB A)^[f] r = r := by
  classical
  have := GaloisInvariantsOfPeriods.fin_k K
  have := Fintype.ofFinite (GaloisInvariantsOfPeriods.kS K)
  choose n n0 hn using fun x : GaloisInvariantsOfPeriods.kS K => x.2.1
  refine ⟨∏ x, n x, Finset.prod_pos fun x _ => n0 x, fun r ⟨c, hc⟩ => ?_⟩
  have e : ∀ m (w : Ainf p) i, (φA^[m] w).coeff i = w.coeff i ^ p ^ m := fun m w i => by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]; rfl
  have e' : ∀ m a (w : Ainf p), (fB A)^[m] (aB A a * iB A w) = aB A a * iB A (φA^[m] w) := fun m a w => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_mul, f_aB, GaloisInvariantsOfPeriods.B_i]; rfl
  simp only [← RingHom.coe_pow] at e' ⊢
  have := (AddSubgroup.closure_le (K := ((fB A ^ ∏ x, n x).eqLocus (RingHom.id _)).toAddSubgroup)).2 (by
    rintro _ ⟨a, w, hw, rfl⟩
    refine (e' _ a w).trans (congrArg (fun w => _ * iB A w) (WittVector.ext fun i => ?_))
    rw [e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨_, hw i⟩)]
    exact pow_fix (hn ⟨_, hw i⟩) _) hc
  refine (isUnit_p_bmaxPlusWithCoefficients.pow c).mul_left_cancel (Eq.trans ?_ this)
  rw [map_mul, map_pow, map_natCast]
end

variable {H : Subgroup (Γ p)}
variable {E : PadicCoeffField p}
theorem cont {c χ : Γ p → OE E} (h : ∀ g ∈ H, ∀ g' ∈ H, c (g * g') = c g + χ g * c g')
    (s : ∀ k : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → (p : OE E) ^ k ∣ c g) :
    ContinuousOn (fun g => (c g : Qp p)) H := fun g hg => Metric.tendsto_nhds.2 fun ε hε => by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt (p := p))
  obtain ⟨U, hU, u⟩ := s k
  have h1 : (fun x => g⁻¹ * x) ⁻¹' U ∈ nhds g :=
    (hU.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp [U.one_mem])
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with x hx hxH
  have h2 : g⁻¹ * x ∈ H := mul_mem (inv_mem hg) hxH
  have e := h g hg _ h2
  rw [mul_inv_cancel_left, ← sub_eq_iff_eq_add'] at e
  rw [dist_eq_norm]
  have := (u _ hx h2).mul_left (χ g)
  rw [← e] at this
  exact ((p_pow_dvd_integers_iff_norm_le E k _).1 this).trans_lt hk
end TotallyRealModularity.H.qa
end
end
