import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalProperties
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
import Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.CyclicAlgebraNorms
import Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
import Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
section

open scoped NumberField TensorProduct Matrix
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open AutomorphicComparison (Rp)

namespace DefiniteUnitaryGroup

def HasseNorm : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [Algebra K M]
  [FiniteDimensional K M] [IsGalois K M], IsCyclic (M ≃ₐ[K] M) → ∀ a : K, a ≠ 0 →
  (∀ w : Pl K, ∃ y : Ew K w ⊗[K] M, Algebra.norm (Ew K w) y = algebraMap K _ a) →
  (∀ φ : K →+* ℝ, letI := φ.toAlgebra; ∃ y : ℝ ⊗[K] M, Algebra.norm ℝ y = φ a) →
  ∃ y : M, Algebra.norm K y = a

section
variable (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
def ReducedNormSurjectiveNormOne : Prop := ∀ z : E, z * star z = 1 → ∃ x : B, x * star x = 1 ∧ reducedNorm₂ n E x = z
end

section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S)
noncomputable def Setup.G1 (T : Set (Pl E)) : Subgroup (FiniteAdelicUnitaryGroup₄ B C) := TrivialComponentsSubgroup B C Tᶜ ⊓ Z.Nrd.ker
def OpenAt : Prop := ∀ (T : Finset (Pl E)) (H Δ : Subgroup (FiniteAdelicUnitaryGroup₄ B C)), (∀ w ∈ T, w ∉ S ∧ conjPlace E w ∈ T) →
  H ≤ Z.G1 T → IsClosed (H : Set (FiniteAdelicUnitaryGroup₄ B C)) → (TrivialComponentsSubgroup B C (T : Set (Pl E))ᶜ : Set (FiniteAdelicUnitaryGroup₄ B C)) ⊆ closure Δ →
  (∀ δ ∈ Δ, ∃ N : ℕ, 0 < N ∧ ∀ h ∈ H, δ * h ^ N * δ⁻¹ ∈ H) →
  (∀ w ∈ T, (prG (B := B) C w '' {h | h ∈ H ∧ h ∈ Z.F.K}).Infinite) →
  (∃ X : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ x ∈ Z.G1 T, ∃ h ∈ H, ∃ a ∈ X, ∃ k ∈ Z.F.K, x = h * a * k) → Z.G1 T ≤ H
end

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open CellEstimates.HeckeCongruences (forms Place IsHecke cyc)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

theorem coarse {Γ : Type} [Group Γ] [t : TopologicalSpace Γ] [IsTopologicalGroup Γ] (N K : Subgroup Γ)
    [N.Normal] (hK : IsOpen (K : Set Γ)) (h : N ≤ K) : ∃ τ : TopologicalSpace Γ, @IsTopologicalGroup Γ τ _ ∧
      IsOpen[τ] (K : Set Γ) ∧ ∀ A A' : Set Γ, (∀ y ∈ A', ∃ a ∈ A, ∃ s ∈ N, y = a * s) →
        closure[t] A' ⊆ closure[τ] A := by
  refine ⟨.induced (QuotientGroup.mk' N) inferInstance, topologicalGroup_induced _,
    ⟨_, QuotientGroup.isOpenMap_coe _ hK, ?_⟩, fun A A' hA x hx => ?_⟩
  · ext x
    refine ⟨fun ⟨y, hy, e⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
    simpa using mul_mem hy (h (QuotientGroup.eq.1 e))
  · rw [@closure_induced]
    refine closure_mono ?_ (image_closure_subset_closure_image QuotientGroup.continuous_mk ⟨x, hx, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, s, hs, rfl⟩ := hA y hy
    exact ⟨a, ha, QuotientGroup.eq.2 (by simpa using hs)⟩

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S)

end DefiniteUnitaryGroup
end
section

open scoped TensorProduct NumberField
open Polynomial IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix

namespace DefiniteUnitaryGroup.HasseNormPrinciple
open CyclicAlgebraConstruction

theorem ex_phi (E : Type) {K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
    (u : Pl K) : ∃ w : Pl E, Nonempty (Ew E w →ₐ[E] Ew K u) := by
  let w : Pl E := u.under (𝓞 E)
  have : u.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  let ψ := UniformSpace.Completion.mapRingHom _
    (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver E K w u).continuous
  let φ : Ew E w →+* Ew K u := (HeightOneSpectrum.adicCompletion.equiv K u).symm.toRingHom.comp
    (ψ.comp (HeightOneSpectrum.adicCompletion.equiv E w).toRingHom)
  refine ⟨w, ⟨{ φ with commutes' := fun e => ?_ }⟩⟩
  apply HeightOneSpectrum.adicCompletion.ext
  exact UniformSpace.Completion.map_coe
    (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver E K w u) ((WithVal.equiv _).symm e)

section
variable {E L K : Type} [Field E] [NumberField E] [IsCMField E] [Field L] [Algebra E L]
  [FiniteDimensional E L] [IsGalois E L] [Field K] [NumberField K] [Algebra E K]

theorem no_real (E : Type) [Field E] [NumberField E] [IsCMField E] {K : Type} [Field K] [Algebra E K]
    (φ : K →+* ℝ) : False := by
  refine IsCMField.complexConj_ne_one E (AlgEquiv.ext fun e => ?_)
  let χ : E →+* ℂ := Complex.ofRealHom.comp (φ.comp (algebraMap E K))
  apply χ.injective
  rw [IsCMField.complexEmbedding_complexConj]
  exact Complex.conj_ofReal _

theorem hasse_aux (H : HasseNorm) (hp : (Module.finrank E L).Prime) (M : Type) [Field M] [Algebra K M]
    (e : K ⊗[E] L ≃ₐ[K] M) (a : E) (ha : a ≠ 0)
    (h : ∀ u : Pl K, ∃ y : Ew K u ⊗[E] L, Algebra.norm (Ew K u) y = algebraMap E _ a) :
    ∃ y : K ⊗[E] L, Algebra.norm K y = algebraMap E K a := by
  have : FiniteDimensional K M := e.toLinearEquiv.finiteDimensional
  have hd : Module.finrank K M = Module.finrank E L := by
    rw [← e.toLinearEquiv.finrank_eq, Module.finrank_baseChange]
  let t : (L ≃ₐ[E] L) → (M ≃ₐ[K] M) := fun g =>
    (e.symm.trans (Algebra.TensorProduct.congr AlgEquiv.refl g)).trans e
  have ht : Function.Injective t := fun g g' hg => AlgEquiv.ext fun x => one_tmul_inj (K := K) (by
    simpa [t] using DFunLike.congr_fun hg (e (1 ⊗ₜ x)))
  have hc : Nat.card (M ≃ₐ[K] M) = Module.finrank K M := le_antisymm
    (by rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le)
    (by rw [hd, ← IsGalois.card_aut_eq_finrank]; exact Nat.card_le_card_of_injective t ht)
  have := IsGalois.of_card_aut_eq_finrank K M hc
  have : Fact (Module.finrank E L).Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := H K M (isCyclic_of_prime_card (hc.trans hd)) (algebraMap E K a)
    ((_root_.map_ne_zero _).2 ha) (fun u => by
      obtain ⟨y, hy⟩ := h u
      let ε := (Algebra.TensorProduct.cancelBaseChange E K (Ew K u) (Ew K u) L).symm.trans
        (Algebra.TensorProduct.congr AlgEquiv.refl e)
      exact ⟨ε y, by rw [Algebra.norm_eq_of_algEquiv, hy, ← IsScalarTower.algebraMap_apply]⟩)
    fun φ => (no_real E φ).elim
  exact ⟨e.symm y, by rw [Algebra.norm_eq_of_algEquiv, hy]⟩

theorem hasse (H : HasseNorm) (hp : (Module.finrank E L).Prime) (a : E) (ha : a ≠ 0)
    (h : ∀ u : Pl K, ∃ y : Ew K u ⊗[E] L, Algebra.norm (Ew K u) y = algebraMap E _ a) :
    ∃ y : K ⊗[E] L, Algebra.norm K y = algebraMap E K a := by
  refine (isField_tensor_or_norm_surjective hp).elim (fun hF => ?_) fun h => h _
  let _ := hF.toField
  exact hasse_aux H hp (K ⊗[E] L) AlgEquiv.refl a ha h
end

section
variable {E B : Type} [Field E] [DivisionRing B] [Algebra E B] [FiniteDimensional E B] {n : ℕ}

theorem embed {K : Type} [Field K] [Algebra E K] [FiniteDimensional E K] (hn : 0 < n)
    (hd : Module.finrank E B = n ^ 2) (hK : Module.finrank E K = n)
    (ψ : K ⊗[E] B ≃ₐ[K] Matrix (Fin n) (Fin n) K) (θ : K) :
    ∃ y : B, ∀ f : E[X], aeval θ f = 0 → aeval y f = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let F : B →ₐ[E] Matrix (Fin n) (Fin n) K :=
    (ψ.toAlgHom.restrictScalars E).comp Algebra.TensorProduct.includeRight
  let v : Fin n → K := 1
  let g : B →ₗ[E] (Fin n → K) :=
    { toFun := fun r => F r *ᵥ v
      map_add' := fun r s => by simp [add_mulVec]
      map_smul' := fun c r => by simp only [map_smul, smul_mulVec, RingHom.id_apply] }
  have hg : ∀ r, g r = F r *ᵥ v := fun r => rfl
  have hi : Function.Injective g := (injective_iff_map_eq_zero g).2 fun r hr => by
    by_contra h0
    apply (one_ne_zero : v ≠ 0)
    rw [← one_mulVec (1 : Fin n → K), ← map_one F, ← inv_mul_cancel₀ h0, map_mul,
      ← mulVec_mulVec, ← hg, hr, mulVec_zero]
  obtain ⟨y, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [hd, hK, Module.finrank_pi_fintype, sq])).1 hi (θ • v)
  have key : ∀ k : ℕ, g (y ^ k) = θ ^ k • v := fun k => by
    induction k with
    | zero => simp [hg]
    | succ k ih =>
      rw [pow_succ, hg, map_mul, ← mulVec_mulVec, ← hg, e, mulVec_smul, ← hg, ih, smul_smul, pow_succ']
  have key' : ∀ f : E[X], g (aeval y f) = aeval θ f • v := fun f => by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, add_smul]
    | monomial k c => simp only [aeval_monomial, ← Algebra.smul_def, map_smul, key, smul_assoc]
  exact ⟨y, fun f hf => hi (by rw [key', hf, zero_smul, map_zero])⟩

variable [NumberField E] [IsCMField E] [StarRing B] [StarModule E B] (N : ReducedNormProperties n E B)
include N

theorem reducedNorm_of_root_irreducible (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) {y : B} {f : E[X]} (hm : f.Monic)
    (hi : Irreducible f) (hf : f.natDegree = n) (h0 : aeval y f = 0) :
    reducedNorm₂ n E y = (-1) ^ n * f.coeff 0 := by
  obtain ⟨q, hq⟩ := N.ex E (1 ⊗ₜ y)
  have h1 : aeval y q = 0 := Algebra.TensorProduct.includeRight_injective (A := E)
    (algebraMap E E).injective (by rw [← aeval_algHom_apply, map_zero]; exact N.root E _ q hq)
  have h2 := congrArg natDegree hq.2
  rw [hq.1.natDegree_pow, LinearMap.charpoly_natDegree, Module.finrank_baseChange, hd, sq] at h2
  obtain rfl : q = f := eq_of_monic_of_dvd_of_natDegree_le hm hq.1
    (by rw [minpoly.eq_of_irreducible_of_monic hi h0 hm]; exact minpoly.dvd E y h1)
    (by rw [hf, Nat.eq_of_mul_eq_mul_left hn h2])
  exact (N.rat E y).symm.trans (reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ (unit_n E E hn) hq)

theorem nmul (x y : B) : reducedNorm₂ n E (x * y) = reducedNorm₂ n E x * reducedNorm₂ n E y := by
  simpa [N.rat] using N.mul E (1 ⊗ₜ x) (1 ⊗ₜ y)

theorem reducedNorm_star₂ (x : B) : reducedNorm₂ n E (star x) = star (reducedNorm₂ n E x) := by
  simpa [N.rat, dagger_tmul₂] using N.dag E ⟨starRingAut, star_star, fun _ => rfl⟩ (1 ⊗ₜ x)

theorem reducedNorm_algebraMap_eq_pow (c : E) : reducedNorm₂ n E (algebraMap E B c) = c ^ n := by
  rw [← N.scal E c, Algebra.TensorProduct.algebraMap_apply']
  exact (N.rat E _).symm

theorem nne {x : B} (hx : x ≠ 0) : reducedNorm₂ n E x ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := reducedNorm₂ n E x⁻¹) (by
    rw [← nmul N, mul_inv_cancel₀ hx, ← map_one (algebraMap E B), reducedNorm_algebraMap_eq_pow N, one_pow])

theorem reducedNormSurjectiveNormOne_of_odd (ho : Odd n) (h : ∀ b : E, b ≠ 0 → ∃ y : B, reducedNorm₂ n E y = b) : ReducedNormSurjectiveNormOne n E B := by
  intro z hz
  have hm : reducedNorm₂ n E (-1 : B) = -1 := by simpa [ho.neg_one_pow] using reducedNorm_algebraMap_eq_pow N (-1)
  by_cases h1 : 1 + z = 0
  · exact ⟨-1, by simp, by rw [hm]; linear_combination -h1⟩
  obtain ⟨y, hy⟩ := h _ h1
  have hb : z * star (1 + z) = 1 + z := by rw [star_add, star_one, mul_add, hz, mul_one, add_comm]
  have hb' : star (1 + z) ≠ 0 := star_ne_zero.2 h1
  let Φ : B →ₗ[E] B := LinearMap.mulRight E y + LinearMap.mulLeft E (star y)
  have hΦ : ∀ s, Φ s = s * y + star y * s := fun s => rfl
  have hi : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun s hs => by
    by_contra h0
    have e : s * y = -1 * (star y * s) := by rw [neg_one_mul]; exact eq_neg_of_add_eq_zero_left hs
    have := congrArg (reducedNorm₂ n E) e
    rw [nmul N, nmul N, nmul N, reducedNorm_star₂ N, hy, hm] at this
    refine mul_ne_zero (mul_ne_zero h1 hb') (nne N h0) ?_
    linear_combination this + reducedNorm₂ n E s * hb
  obtain ⟨s, hs⟩ := LinearMap.injective_iff_surjective.1 hi 1
  have hs' : star s = s := hi (by
    have := congrArg star hs
    rw [hΦ, star_add, star_mul, star_mul, star_star, star_one, add_comm] at this
    rw [hs, hΦ, this])
  have e : star (s * y) = 1 - s * y := by rw [star_mul, hs', ← hs, hΦ, add_sub_cancel_left]
  have y0 : y ≠ 0 := by rintro rfl; simp [hΦ] at hs
  have s0 : s ≠ 0 := by rintro rfl; simp at hs
  have t0 : s * y ≠ 0 := mul_ne_zero s0 y0
  have t1 := star_ne_zero.2 t0
  have hc : Commute (s * y) (star (s * y)) := by
    rw [e]; exact (Commute.one_right _).sub_right (Commute.refl _)
  refine ⟨s * y * (star (s * y))⁻¹, ?_, mul_right_cancel₀ (nne N t1) ?_⟩
  · generalize s * y = t at *
    rw [star_mul, star_inv₀, star_star, mul_assoc, ← mul_assoc _ t⁻¹, ← hc.inv_left₀.inv_right₀.eq,
      mul_assoc, inv_mul_cancel₀ t1, mul_one, mul_inv_cancel₀ t0]
  · rw [← nmul N, inv_mul_cancel_right₀ t1, star_mul, hs', nmul N, nmul N, reducedNorm_star₂ N, hy, ← mul_assoc, hb,
      mul_comm]
end
end DefiniteUnitaryGroup.HasseNormPrinciple
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Filter

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup
namespace StrongApproximationClosure

theorem cls_ker {G A : Type} [Group G] [CommGroup A] (ν : G →* A) (Γ K : Subgroup G) (X : Finset G)
    (h : ∀ x, ∃ γ ∈ Γ, ∃ a ∈ X, ∃ k ∈ K, x = γ * a * k)
    (hU : {y | (∃ γ ∈ Γ, ν γ = y) ∧ ∃ k ∈ K, ν k = y}.Finite) :
    ∃ X' : Finset G, ∀ x, ν x = 1 → ∃ γ ∈ Γ, ν γ = 1 ∧ ∃ a ∈ X', ∃ k ∈ K, x = γ * a * k := by
  have f : ∀ a : G, {y | ∃ γ ∈ Γ, ν γ = y ∧ ∃ k ∈ K, ν (γ * a * k) = 1}.Finite := fun a => by
    rcases Set.eq_empty_or_nonempty {y | ∃ γ ∈ Γ, ν γ = y ∧ ∃ k ∈ K, ν (γ * a * k) = 1} with
      e | ⟨_, γ₀, h0, rfl, k₀, hk0, e0⟩
    · rw [e]; exact Set.finite_empty
    refine (hU.image (ν γ₀ * ·)).subset ?_
    rintro _ ⟨γ, hγ, rfl, k, hk, e⟩
    refine ⟨ν (γ₀⁻¹ * γ), ⟨⟨_, mul_mem (inv_mem h0) hγ, rfl⟩, k₀ * k⁻¹, mul_mem hk0 (inv_mem hk), ?_⟩,
      by simp⟩
    have := e.trans e0.symm
    simp only [map_mul, map_inv] at this ⊢
    rw [mul_right_comm, mul_right_comm (ν γ₀), mul_left_inj] at this
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, this, inv_mul_cancel_left]
  have c : ∀ y : A, ∃ γ' ∈ Γ, (∃ γ ∈ Γ, ν γ = y) → ν γ' = y := fun y => by
    by_cases e : ∃ γ ∈ Γ, ν γ = y
    · obtain ⟨γ, a, b⟩ := e; exact ⟨γ, a, fun _ => b⟩
    · exact ⟨1, one_mem _, fun h => (e h).elim⟩
  choose r hr hr' using c
  refine ⟨X.biUnion fun a => (f a).toFinset.image fun y => r y * a, fun x hx => ?_⟩
  obtain ⟨γ, hγ, a, ha, k, hk, rfl⟩ := h x
  refine ⟨γ * (r (ν γ))⁻¹, mul_mem hγ (inv_mem (hr _)), by simp [hr' _ ⟨γ, hγ, rfl⟩], r (ν γ) * a,
    Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image_of_mem _
      ((Set.Finite.mem_toFinset _).2 ⟨γ, hγ, rfl, k, hk, hx⟩)⟩, k, hk, by simp [mul_assoc]⟩

theorem pow_conj {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G)
    (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (d : G) :
    ∃ N : ℕ, 0 < N ∧ ∀ k ∈ K, d * k ^ N * d⁻¹ ∈ K := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  let L : Subgroup K := K.comap ((MulAut.conj d).toMonoidHom.comp K.subtype)
  have hL : IsOpen (L : Set K) := ho.preimage (f := fun k : K => d * k.1 * d⁻¹) (by fun_prop)
  have := L.quotient_finite_of_isOpen hL
  have : L.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨L.index.factorial, Nat.factorial_pos _, fun k hk =>
    Subgroup.pow_mem_of_index_ne_zero_of_dvd (H := L) this.index_ne_zero ⟨k, hk⟩
      fun m a b => Nat.dvd_factorial a b⟩

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S)

def IsConjugationStablePlaceSet (T : Set (Pl E)) : Prop := ∀ w ∈ T, conjPlace E w ∈ T
theorem IsConjugationStablePlaceSet.compl {T : Set (Pl E)} (h : IsConjugationStablePlaceSet T) : IsConjugationStablePlaceSet Tᶜ := fun w hw e => hw (cPl_cPl w ▸ h _ e)
theorem IsConjugationStablePlaceSet.union {T T' : Set (Pl E)} (h : IsConjugationStablePlaceSet T) (h' : IsConjugationStablePlaceSet T') : IsConjugationStablePlaceSet (T ∪ T') :=
  fun w hw => hw.imp (h w) (h' w)
theorem IsConjugationStablePlaceSet.pair (w : Pl E) : IsConjugationStablePlaceSet {w, conjPlace E w} := by rintro u (rfl | rfl) <;> simp [cPl_cPl]

variable {T : Set (Pl E)}
include Z in
theorem exists_componentProjection (h : IsConjugationStablePlaceSet T) : ∃ p : FiniteAdelicUnitaryGroup₄ B C →* FiniteAdelicUnitaryGroup₄ B C, ∀ g w,
    prG C w (p g) = if w ∈ T then prG C w g else 1 := by
  choose p h1 h2 using Z.H.dec T h
  have e : ∀ g w, prG C w (p g) = if w ∈ T then prG C w g else 1 := fun g w => by
    split_ifs with a; exacts [h1 g w a, h2 g w a]
  exact ⟨MonoidHom.mk' p fun a b => Z.H.ext_unitaryComponent fun w => by
    rw [map_mul, e, e, e]; split_ifs <;> simp, e⟩

noncomputable def pj (h : IsConjugationStablePlaceSet T) : FiniteAdelicUnitaryGroup₄ B C →* FiniteAdelicUnitaryGroup₄ B C := (exists_componentProjection Z h).choose
theorem localComponent_one_add_sum_single (T : Finset (Pl E)) (y : ∀ u, LocalAlgebraAt B u) (w : Pl E) :
    pr B w (1 + ∑ u ∈ T, singleAdelicAlgebra u (y u - 1)) = if w ∈ T then y w else 1 := by
  rw [map_add, map_one, map_sum]
  split_ifs with a
  · rw [Finset.sum_eq_single w (fun u _ h => pr_singleAdelicAlgebra_ne h.symm _) (fun h => (h a).elim), pr_singleAdelicAlgebra]; simp
  · rw [Finset.sum_eq_zero fun u hu => pr_singleAdelicAlgebra_ne (fun e : w = u => a (e ▸ hu)) _, add_zero]

theorem one_of_pr' {w : Pl E} {γ : FiniteAdelicUnitaryGroup₄ B C} (h : γ ∈ RationalPoints B C) (e : prG C w γ = 1) : γ = 1 := by
  obtain ⟨b, rfl⟩ := (range_jG_eq_rationalPoints (B := B) (C := C)).ge h
  have : Nontrivial (Ew E w ⊗[E] B) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
    E (Ew E w) B (algebraMap E B).injective
  have : (b : B) = 1 := RingHom.injective
    (Algebra.TensorProduct.includeRight (R := E) (A := Ew E w) (B := B)).toRingHom
    ((congrArg Units.val e).trans (map_one _).symm)
  rw [show b = 1 from Subtype.ext this, map_one]

end StrongApproximationClosure
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Filter

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup
namespace StrongApproximationClosure

theorem rinv {R : Type} [Ring R] {a b : R} (h : a * b = 1) (h' : b * a = 1) : Ring.inverse a = b :=
  Ring.inverse_unit ⟨a, b, h, h'⟩

theorem cay {B : Type} [DivisionRing B] [StarRing B] [CharZero B] (b : B) :
    1 + (b - star b) ≠ 0 ∧ 2 * (1 + (b - star b))⁻¹ - 1 ∈ unitary B := by
  have hs : star (b - star b) = -(b - star b) := by simp
  generalize b - star b = y at hs
  have h1 : 1 + y ≠ 0 := fun e => by
    have e' : y = -1 := (neg_eq_of_add_eq_zero_right e).symm
    rw [e'] at hs
    simp only [star_neg, star_one, neg_neg] at hs
    exact two_ne_zero (α := B) (by rw [← one_add_one_eq_two]; nth_rewrite 1 [← hs]; simp)
  have h2 : 1 - y ≠ 0 := fun e => h1 (by
    have := congrArg star e
    rwa [star_sub, hs, star_one, star_zero, sub_neg_eq_add] at this)
  have k : (1 - y)⁻¹ * 2 * (1 + y)⁻¹ = (1 + y)⁻¹ + (1 - y)⁻¹ := by
    rw [show (2 : B) = (1 - y) + (1 + y) by rw [← one_add_one_eq_two]; abel, mul_add, add_mul,
      inv_mul_cancel₀ h2, mul_assoc (1 - y)⁻¹, mul_inv_cancel₀ h1, one_mul, mul_one]
  have : star (2 * (1 + y)⁻¹ - 1) * (2 * (1 + y)⁻¹ - 1) = 1 := by
    rw [star_sub, star_mul, star_inv₀, star_add, hs, star_one, star_ofNat, ← sub_eq_add_neg]
    generalize (1 + y)⁻¹ = a at k
    generalize (1 - y)⁻¹ = a' at k
    have k' : a' * a + a' * a = a + a' := by rw [← k]; noncomm_ring
    have : (a' * 2 - 1) * (2 * a - 1) = (a' * a + a' * a) + (a' * a + a' * a) - a - a - a' - a' + 1 := by
      noncomm_ring
    rw [this, k']; abel
  exact ⟨h1, this, mul_eq_one_comm.1 this⟩

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S)

theorem inv_cont {u : Pl E} (ψ : LocalAlgebraAt B u ≃ₐ[Ew E u] Matrix (Fin n) (Fin n) (Ew E u)) {x : LocalAlgebraAt B u}
    (hx : IsUnit x) : ContinuousAt Ring.inverse x := by
  have e : (Ring.inverse : LocalAlgebraAt B u → _) = fun y => ψ.symm (ψ y)⁻¹ := funext fun y => by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    by_cases h : IsUnit y
    · obtain ⟨y, rfl⟩ := h
      rw [rinv (a := ψ y) (b := ψ (y⁻¹).1) (by rw [← map_mul]; simp) (by rw [← map_mul]; simp)]; simp
    · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ (by simpa using h), map_zero]
  have : IsModuleTopology (Ew E u) (Matrix (Fin n) (Fin n) (Ew E u)) :=
    inferInstanceAs (IsModuleTopology (Ew E u) (Fin n → Fin n → Ew E u))
  let φ := linHomeo ψ.toLinearEquiv
  rw [e]
  refine φ.symm.continuous.continuousAt.comp (ContinuousAt.comp (f := ψ)
    (continuousAt_matrix_inv _ ?_) φ.continuous.continuousAt)
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).1 (hx.map ψ)).ne_zero

theorem u1_inf : {t : E | star t * t = 1}.Infinite := by
  obtain ⟨e, he⟩ : ∃ e : E, star e ≠ e := by
    by_contra! h
    exact IsCMField.complexConj_ne_one E (AlgEquiv.ext h)
  obtain ⟨δ, d0, hd⟩ : ∃ δ : E, δ ≠ 0 ∧ star δ = -δ := ⟨e - star e, sub_ne_zero.2 he.symm, by simp⟩
  have h1 : ∀ a : ℕ, (a : E) - δ ≠ 0 := fun a h => by
    have h' := congrArg star h
    rw [star_sub, hd, star_natCast, star_zero] at h'
    exact d0 (by linear_combination (h' - h) / 2)
  have h2 : ∀ a : ℕ, (a : E) + δ ≠ 0 := fun a h => h1 a (by
    simpa [hd, sub_eq_add_neg] using congrArg star h)
  refine Set.infinite_of_injective_forall_mem (f := fun a : ℕ => ((a : E) + δ) / (a - δ))
    (fun a b h => ?_) fun a => ?_
  · rw [div_eq_div_iff (h1 a) (h1 b)] at h
    have : (a : E) = b := mul_left_cancel₀ d0 (by linear_combination -h / 2)
    exact_mod_cast this
  · have := h1 a
    have := h2 a
    simp only [Set.mem_ofPred_eq, star_div₀, star_add, star_sub, hd, star_natCast, sub_neg_eq_add,
      ← sub_eq_add_neg]
    field_simp

variable {T : Finset (Pl E)}
end StrongApproximationClosure
end DefiniteUnitaryGroup
end
