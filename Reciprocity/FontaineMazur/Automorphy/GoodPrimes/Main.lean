import Reciprocity.FontaineMazur.Automorphy.Main
import Reciprocity.FontaineMazur.Automorphy.GoodPrimes.RegularPrimes
import Reciprocity.FontaineMazur.Automorphy.GoodPrimes.Unramified

open NumberField IsDedekindDomain Polynomial Filter

namespace FontaineMazurTheory

namespace Automorphy.Completion

open Character Character.Euler Traces.Galois

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω]

theorem exists_isExact {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ) {bad w} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} (h : IsArithmetic bad ⊤ w τ) {n : ℕ}
    (rank : τ 1 = n) : ∃ a : ℕ → Fin n → ℂ, (∀ p i, ‖a p i‖ = 1) ∧ IsExact σ bad w τ (ofFn a) := by
  have each (p : ℕ) : ∃ a : Fin n → ℂ, (∀ i, ‖a i‖ = 1) ∧ ∀ φ, IsGoodFrobenius bad p φ → ∀ j : ℕ, σ (τ (φ ^ j)) / (√p : ℝ) ^ (j * w) = ∑ i, a i ^ j := by
    by_cases good : ∃ φ : Gal(Ω/ℚ), IsGoodFrobenius bad p φ
    swap; · exact ⟨1, by simp, fun φ k => (good ⟨φ, k⟩).elim⟩
    obtain ⟨φ, hφ⟩ := good
    obtain ⟨⟨Y⟩, unit, hY⟩ := exists_unitary_eigenvalues (σ := σ) (f := 1) h.1 hφ trivial
    obtain rfl : n = Y.length := by simpa [rank] using hY 0
    refine ⟨fun i => Y[i.1], fun i => unit _ (List.getElem_mem _), fun ψ hψ j => ?_⟩
    rw [h.apply_pow_eq hψ hφ, Fin.sum_univ_fun_getElem Y (· ^ j)]
    simpa using hY j
  choose a unit eq using each
  exact ⟨a, unit, fun hφ j => by rw [eq _ _ hφ, sums, ofFn, Multiset.map_map]; rfl⟩

def MatchesExactly {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ) (bad : Finset ℕ) (w : ℕ)
    (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (π : RamanujanSelberg.RealIsobaricSum F) : Prop :=
  ∀ (v : Place F) φ (Z : Multiset ℂ), IsGoodFrobenius bad v.residueChar φ →
    (∀ i : ℕ, σ (τ (φ ^ i)) / (√v.residueChar : ℝ) ^ (i * w) = (Z.map (· ^ i)).sum) → π.HasIsobaricSatakeParameters v Z

theorem exists_exact_sum [Borrowed] {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) {bad w n} {χ : Fin n → Gal(Ω/ℚ) → PadicAlgCl ℓ}
    (h : ∀ i, IsArithmetic bad ⊤ w (χ i)) (irr : ∀ i, IsIrreducibleTrace ⊤ (χ i)) :
    ∃ f : Fin n → RamanujanSelberg.Form ℚ, (∀ i, (f i).IsTemperedAtAlmostAllPlaces) ∧ MatchesExactly σ.toRingHom bad w (∑ i, χ i) ⟨n, f, 0⟩ := by
  choose r pos rank _ using fun i => (irr i).exists_rank
  choose a unit eq using fun i => exists_isExact σ.toRingHom (h i) (rank i)
  have rational (i) : IsRational σ.toRingHom w (χ i) (ofFn (a i)) :=
    ⟨⟨bad, h i⟩, bad.eventually_cofinite_notMem.mono fun p good hp φ hφ => eq i ⟨hp, good, hφ⟩⟩
  choose φ cusp sat using fun i => (rational i).exists_exact (pos i) (unit i) ((rational i).isCuspidal (irr i) (pos i) (unit i))
  replace sat (i) (v : Place ℚ) (good) := sat i v (IsExact.isRegular (eq i) (h i) (irr i) v.residueChar_prime good)
  refine ⟨fun i => ⟨r i, pos i, φ i, cusp i⟩, fun i => (tendsto_residueChar.eventually bad.eventually_cofinite_notMem).mono fun v good =>
    ⟨_, sat i v good, Multiset.forall_mem_map_iff.2 fun _ _ => unit ..⟩,
    fun v ψ Z hψ hZ => ⟨_, (sat · v hψ.good), Linear.eq_of_powerSums fun m => ?_⟩⟩
  rw [← hZ, Finset.sum_apply, map_sum, Finset.sum_div]
  simp only [eq _ hψ, sums, Pi.zero_apply, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id']
  exact (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun z : ℂ => z ^ m)) (fun i => ofFn (a i) v.residueChar) .univ).symm

end Automorphy.Completion

end FontaineMazurTheory
