import ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.DifferenceOperator
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundedFunctions
import ArtinConjecture.SolubleLayers.LinearMethod.Twists
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Polynomial
variable {p : ℕ} [Fact p.Prime] {G : Type} [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem Div.exists_multiple (C : Type) {A : Type} [Field C] [IsAlgClosed C] [CommRing A] [Algebra C A] [FiniteDimensional C A] [IsLocalRing A]
    {P : A[X]} (hP : ∃ i, IsUnit (P.coeff i)) : (∃ N : ℕ, ∀ a : A, ¬ IsUnit a → a ^ N = 0) ∧ ∃ Q : C[X], Q ≠ 0 ∧ P ∣ Q.map (algebraMap C A) := by
  have := IsArtinianRing.of_finite C A
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  have nil : ∀ a : A, ¬ IsUnit a → a ^ N = 0 := fun a h => hN.le (Ideal.pow_mem_pow (IsLocalRing.maximalIdeal_le_jacobson _ h) N)
  have π : A →ₐ[C] C := (IsAlgClosed.lift (R := C)).comp (Ideal.Quotient.mkₐ C (IsLocalRing.maximalIdeal A))
  obtain ⟨n, h⟩ := (Polynomial.isNilpotent_iff (P := (P.map π.toRingHom).map (algebraMap C A) - P)).2 fun i =>
    ⟨N, nil _ fun u => (u.map π).ne_zero (by simp)⟩
  obtain ⟨i, u⟩ := hP
  refine ⟨⟨N, nil⟩, P.map π.toRingHom ^ n, pow_ne_zero _ fun z => (u.map π).ne_zero (by simpa using congrArg (coeff · i) z), ?_⟩
  have := sub_dvd_pow_sub_pow ((P.map π.toRingHom).map (algebraMap C A)) ((P.map π.toRingHom).map (algebraMap C A) - P) n
  rwa [h, sub_zero, sub_sub_cancel, ← Polynomial.map_pow] at this

theorem Div.dense (H : Type) [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] :
    Dense (Submodule.span ℂ_[p] (Chars.toFn '' (CommMonoid.torsion (Chars H ℂ_[p]) : Set (Chars H ℂ_[p]))) : Set C(H, ℂ_[p])) :=
  Chars.dense_span (p := p) _ fun _ h => not_not.1 fun k => (Chars.exists_ne_one (p := p) ℂ_[p] k).elim fun χ k => k.2 (h χ k.1)

set_option maxHeartbeats 800000 in
theorem exists_div (C : Type) {A : Type} [NontriviallyNormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [IsAlgClosed C]
    [NormedCommRing A] [IsUltrametricDist A] [NormedAlgebra ℂ_[p] A] [NormedAlgebra C A] [IsScalarTower ℂ_[p] C A]
    [FiniteDimensional C A] [IsLocalRing A] [CommGroup G] [IsTopologicalGroup G] (ν : G →ₜ* Multiplicative ℤ_[p]) {φ : G}
    (hφ : Tendsto (fun n => φ ^ p ^ n) atTop (𝓝 1)) (hν : ν φ ≠ 1) {P : A[X]} (hP : ∃ i, IsUnit (P.coeff i)) :
    ∃ D : Meas p G A →L[ℂ_[p]] Meas p G A, (∀ (a : A) μ, D (a • μ) = a • D μ) ∧ ∀ (χ : Chars G ℂ_[p]) (μ μ' : Meas p G A),
      (∀ ξ : Chars (Multiplicative ℤ_[p]) ℂ_[p], IsOfFinOrder ξ → ∀ a : Aˣ, P.eval (algebraMap ℂ_[p] A ((χ * ξ.comp ν) φ)) = a →
        μ (fn (χ * ξ.comp ν)) = a * μ' (fn (χ * ξ.comp ν))) → D μ (fn χ) = μ' (fn χ) := by
  have := FiniteDimensional.complete C A
  obtain ⟨l, hl⟩ : ∃ l : Chars G ℂ_[p] → C(Multiplicative ℤ_[p], ℂ_[p]) →L[ℂ_[p]] C(G, ℂ_[p]), ∀ χ h g, l χ h g = χ g * h (ν g) :=
    ⟨fun χ => (ContinuousLinearMap.mul ℂ_[p] _ (fn χ)).comp (ContinuousMap.compCLM ℂ_[p] ℂ_[p] ν.toContinuousMap), fun _ _ _ => rfl⟩
  obtain ⟨b, b1, b2, b3⟩ := Div.exists_binom (a := (ν φ).toAdd) hν
  obtain ⟨S, hS⟩ := Div.exists_section hφ (fun n => (b n).comp ⟨fun g => (ν g).toAdd, continuous_toAdd.comp' (map_continuous ν)⟩) (fun _ _ => b1 _ _) (fun _ => b2 _)
    fun n g => by simpa using b3 n (ν g).toAdd
  have d : ∀ χ, Set.MapsTo (Div.diff p φ) (.range (l χ)) (.range (l χ)) := by
    rintro χ _ ⟨h, rfl⟩
    exact ⟨(χ φ : ℂ_[p]) • h.comp (.mulLeft (ν φ)) - h, by ext g; rw [Div.diff_apply, hl, hl, hl]; simp; ring⟩
  obtain ⟨⟨N, nil⟩, Q, q0, dvd⟩ := Div.exists_multiple C hP
  obtain ⟨D, g, e⟩ := Div.exists_left_inv (V := fun χ => .range (l χ)) (S := S) (Div.tr_good fun χ μ h f m => h _ (d χ m))
    (Div.tr_good fun χ μ z f m => (μ.hasSum (hS f).1).unique (hasSum_zero.congr_fun fun n => z _ (by
      obtain ⟨h, e⟩ := (d χ).iterate n m
      rw [ContinuousLinearMap.coe_pow', ← e]
      exact ⟨(b (n + 1)).comp ⟨_, continuous_toAdd⟩ * h, by ext g; simp [hl, mul_left_comm]⟩)))
    (Div.diff_le p φ) (fun f => (hS f).2.1) (Div.tendsto_diff hφ) (fun f => (hS f).2.2) q0 dvd
  have t : ∀ (μ : Meas p G A) (χ : Chars G ℂ_[p]), (Div.tr A (Div.diff p φ) + 1) μ (fn χ) = algebraMap ℂ_[p] A (χ φ) * μ (fn χ) := fun μ χ => by
    rw [← Algebra.smul_def, ← map_smul]
    exact (map_add μ _ _).symm.trans (congrArg μ (by ext g; simp [Div.diff_apply]))
  generalize Div.tr A (Div.diff p φ) + 1 = T at e t
  have ev : ∀ (R : A[X]) μ (χ : Chars G ℂ_[p]), aeval T R μ (fn χ) = R.eval (algebraMap ℂ_[p] A (χ φ)) * μ (fn χ) := fun R μ χ => by
    induction R using Polynomial.induction_on with
    | C a => simp
    | add _ _ a b => simp [a, b, add_mul]
    | monomial n a h => rw [pow_succ', mul_left_comm, map_mul, Module.End.mul_apply, aeval_X, t, h, eval_mul (p := X), eval_X, mul_assoc]
  refine ⟨⟨D.restrictScalars ℂ_[p], g.1⟩, D.map_smul, fun χ μ μ' h => ?_⟩
  have z : (aeval T (P ^ N) (μ - aeval T P μ')).comp (l χ) = 0 := by
    refine ContinuousLinearMap.ext_on (Div.dense (Multiplicative ℤ_[p])) ?_
    rintro _ ⟨ξ, f, rfl⟩
    rw [ContinuousLinearMap.comp_apply, show l χ (Chars.toFn ξ) = fn (χ * ξ.comp ν) from ContinuousMap.ext (hl _ _), ev, eval_pow,
      ContinuousLinearMap.sub_apply, ev]
    exact mul_eq_zero_of_ne_zero_imp_eq_zero fun n => sub_eq_zero.2 (h ξ f (not_imp_comm.1 (nil _) n).unit rfl)
  have := (mul_mem g (pow_mem g N)).2 χ (aeval T (P ^ N) (μ - aeval T P μ')) (Set.forall_mem_range.2 (DFunLike.congr_fun z)) (fn χ) ⟨1, by ext; simp [hl]⟩
  rw [← Module.End.mul_apply, map_pow, mul_assoc, pow_mul_pow_eq_one N e, mul_one, map_sub, ← Module.End.mul_apply, e] at this
  exact sub_eq_zero.1 this

end ArtinSoluble.L.Multivectors
