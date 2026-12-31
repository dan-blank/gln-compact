import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.PrimeFieldRepresentation
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Functoriality.SmallRank.Assembly.GaloisComparison.CoefficientFields
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.TracesInFiniteField
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.InducedExistence
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (K0 Jac ActsOnRootsOfUnityByPow)
open DworkFamily.M (HasFrobeniusFixedEntries)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.D.p

theorem pw {k : Type} [Monoid k] {x : k} {p a f : ℕ} (h : x ^ p ^ a = x) (d : a ∣ f) : x ^ p ^ f = x := by
  obtain ⟨c, rfl⟩ := d
  induction c with
  | zero => simp
  | succ c ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, h]

theorem exists_rational_over_finite_field {p : ℕ} [Fact p.Prime] {H : Subgroup G} {ρ : Rep 2 (kl p)} (h : IsOpenKernelHom H ρ) :
    ∃ a, 0 < a ∧ ∀ f, a ∣ f → ∀ g ∈ H, HasFrobeniusFixedEntries (p ^ f) (ρ g) := by
  obtain ⟨hm, N, fN, k⟩ := h
  have : Finite (G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal N)
  have := Fintype.ofFinite (G ⧸ Gal N)
  have ex : ∀ q : G ⧸ Gal N, ∃ s, ∀ g ∈ H, (g : G ⧸ Gal N) = q → ρ g = s := fun q => by
    by_cases e : ∃ g ∈ H, (g : G ⧸ Gal N) = q
    · obtain ⟨g, hg, rfl⟩ := e
      refine ⟨ρ g, fun g' hg' e => ?_⟩
      have m := mul_mem (inv_mem hg') hg
      have := hm g' hg' _ m
      rw [mul_inv_cancel_left, k _ ⟨m, QuotientGroup.eq.1 e⟩, mul_one] at this
      exact this.symm
    · exact ⟨1, fun g hg c => (e ⟨g, hg, c⟩).elim⟩
  choose s hs using ex
  choose a a0 ha using DworkFamily.Q.ResidualTraceField.pow_unit (p := p)
  refine ⟨∏ x : (G ⧸ Gal N) × Fin 2 × Fin 2, a ((s x.1).val x.2.1 x.2.2), Finset.prod_pos fun _ _ => a0 _,
    fun f d g hg i j => ?_⟩
  rw [hs _ g hg rfl]
  exact pw (ha _) ((Finset.dvd_prod_of_mem (fun x : (G ⧸ Gal N) × Fin 2 × Fin 2 => a ((s x.1).val x.2.1 x.2.2))
    (Finset.mem_univ ((g : G ⧸ Gal N), i, j))).trans d)

theorem gal_adj {S : Set Qb} {g : G} : g ∈ Gal (IntermediateField.adjoin ℚ S) ↔ ∀ y ∈ S, g y = y :=
  ((IntermediateField.mem_fixingSubgroup_iff _ _).trans (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ (S := S) g))

variable {N : ℕ}
theorem gal_K0 {g : G} : g ∈ Gal (K0 N 2 (N - 1)) ↔ ∀ z : Qb, z ^ N = 1 → g (z + z ^ (N - 1)) = z + z ^ (N - 1) := by
  rw [K0, gal_adj]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one, zero_add]
  exact ⟨fun h z hz => h _ ⟨z, hz, rfl⟩, by rintro h _ ⟨z, hz, rfl⟩; exact h z hz⟩

theorem K0_le : K0 N 2 (N - 1) ≤ cyc N := PotentialModularityFields₂.le_of_gal fun g hg => gal_K0.2 fun z hz => by
  rw [map_add, map_pow, mem_Gal_cyc.1 hg z hz]

theorem normal_K0 : IsGaloisOverRat₂ (K0 N 2 (N - 1)) := fun g h hh => gal_K0.2 fun z hz => by
  have := gal_K0.1 hh (g⁻¹ z) (by rw [← map_pow, hz, map_one])
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, map_add, map_pow, this]
  simp

theorem cc_root (h0 : 0 < N) {c : G} (hc : IsComplexConjugation₄ c) {z : Qb} (hz : z ^ N = 1) : c z = z ^ (N - 1) := by
  obtain ⟨φ, hφ⟩ := hc
  have n : ‖φ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hz, map_one]) h0.ne'
  have e : z ^ (N - 1) = z⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel h0, hz])
  apply φ.injective
  rw [hφ, e, map_inv₀, Complex.inv_eq_conj n]; rfl

theorem cc_K0 (h0 : 0 < N) {c : G} (hc : IsComplexConjugation₄ c) : c ∈ Gal (K0 N 2 (N - 1)) := gal_K0.2 fun z hz => by
  have a := cc_root h0 hc hz
  have b : c (c z) = z := by rw [← AlgEquiv.mul_apply, SmoothingRotationAverages.cc_sq hc]; rfl
  rw [← a, map_add, b, add_comm]

theorem cyc_ab (h0 : 0 < N) (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ Gal (cyc N) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have k : ∀ g : G, ∃ i, ∀ z : Qb, z ^ N = 1 → g z = z ^ i := fun g => by
    obtain ⟨i, -, e⟩ := hζ.eq_pow_of_pow_eq_one (ξ := g ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
    refine ⟨i, fun z hz => ?_⟩
    obtain ⟨m, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, ← e, ← pow_mul, ← pow_mul, mul_comm]
  obtain ⟨i, hi⟩ := k a
  obtain ⟨j, hj⟩ := k b
  refine mem_Gal_cyc.2 fun z hz => ?_
  have y : (a⁻¹ (b⁻¹ z)) ^ N = 1 := by rw [← map_pow, ← map_pow, hz, map_one, map_one]
  have e : a (b (a⁻¹ (b⁻¹ z))) = b (a (a⁻¹ (b⁻¹ z))) := by
    rw [hj _ y, hi _ y, map_pow, map_pow, hj _ y, hi _ y, ← pow_mul, ← pow_mul, mul_comm]
  simp only [AlgEquiv.mul_apply]
  rw [e]; simp

theorem tr_F1 (h0 : 0 < N) {F : Fld} (tF : TR F) : TR (F ⊔ K0 N 2 (N - 1)) := by
  have := fd_cyc h0
  exact PolarisedDeformation.hf.tr_of (fd_sup tF.1 (PolarisedDeformation.hf.fd_le K0_le)) fun c hc => mem_Gal_sup.2 ⟨PolarisedDeformation.hf.tr_conj tF hc, cc_K0 h0 hc⟩

end TotallyRealModularity.D.p
end
end
