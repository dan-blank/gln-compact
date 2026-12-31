import Reciprocity.FontaineMazur.Comparison.Ramification.RamificationIndices

open NumberField IsDedekindDomain Polynomial Matrix
open scoped Pointwise

namespace FontaineMazurTheory.Checks.TateTwistExamples

variable {F K R : Type*} [Field F] [Field K] [Algebra F K] [CommRing R] {r : ℕ}

scoped instance instSMulCommClassAlgEquivRingOfIntegers_reciprocity : SMulCommClass Gal(K/F) (𝓞 F) (𝓞 K) := ⟨fun σ a x => by
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
  congr 1
  exact RingOfIntegers.ext (σ.commutes (a : F))⟩

scoped instance instIsInvariantRingOfIntegersAlgEquivOfIsGalois [IsGalois F K] : Algebra.IsInvariant (𝓞 F) (𝓞 K) Gal(K/F) := ⟨fun x hx => by
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (x : K)).2
    fun σ => congrArg (fun z : 𝓞 K => (z : K)) (hx σ)
  have hi : IsIntegral ℤ y :=
    (isIntegral_algHom_iff (algebraMap F K).toIntAlgHom (algebraMap F K).injective).1
      (by rw [RingHom.toIntAlgHom_apply, hy]; exact x.isIntegral_coe)
  exact ⟨⟨y, hi⟩, RingOfIntegers.ext hy⟩⟩

scoped instance instContinuousSMulAlgEquivRingOfIntegersOfIsGaloisOfDiscreteTopology [IsGalois F K] [TopologicalSpace (𝓞 K)] [DiscreteTopology (𝓞 K)] :
    ContinuousSMul Gal(K/F) (𝓞 K) := continuousSMul_iff_stabilizer_isOpen.2 fun x =>
  Subgroup.isOpen_mono (H₁ := MulAction.stabilizer Gal(K/F) (x : K))
    (fun _ hσ => RingOfIntegers.ext hσ) (stabilizer_isOpen_of_isIntegral (K := F) (x : K))

variable [NumberField F]

def GoodAt (ρ : Gal(K/F) →* GL (Fin r) R) (𝔭 : HeightOneSpectrum (𝓞 F)) (Q : R[X]) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 K), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
    (∀ σ ∈ 𝔓.inertia Gal(K/F), ρ σ = 1) ∧
    ∀ σ : Gal(K/F), (∀ x : 𝓞 K, σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
      (ρ σ⁻¹).val.charpoly = Q

def Hypotheses {E : Type} [Field E] {ℓ : ℕ} [Fact ℓ.Prime] (j : E →+* PadicAlgCl ℓ) (w : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]) : Prop :=
  Continuous ρ ∧ (∀ 𝔭 ∉ S, GoodAt ρ 𝔭 ((P 𝔭).map j)) ∧
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) ∧
    ∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots,
      ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)

def Conclusion (S : Finset (HeightOneSpectrum (𝓞 F))) (f : HeightOneSpectrum (𝓞 F) → ℂ → ℂ)
    (m : ℕ) : Prop :=
  ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ {s | 0 < s.re} ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun 𝔭 : {𝔭 // 𝔭 ∉ S} => f 𝔭.1 s) (Λ s / (s - 1) ^ m)) ∧
    ∀ s : ℂ, 0 < s.re → Λ s = 0 → s.re = 1 / 2

def NoSubspace {G : Type*} (M : G → Matrix (Fin r) (Fin r) R) : Prop :=
  ∀ W : Submodule R (Fin r → R), (∀ σ, ∀ v ∈ W, M σ *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

theorem frob_iff (𝔭 : HeightOneSpectrum (𝓞 F)) (𝔓 : Ideal (𝓞 K)) [h : 𝔓.LiesOver 𝔭.asIdeal]
    (σ : Gal(K/F)) :
    (∀ x : 𝓞 K, σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) ↔ IsArithFrobAt (𝓞 F) σ 𝔓 := by
  rw [h.over]
  rfl

attribute [local instance] Ideal.Quotient.field in
variable (K) in
theorem exists_frob [IsGalois F K] (𝔭 : HeightOneSpectrum (𝓞 F)) :
    ∃ (𝔓 : Ideal (𝓞 K)) (σ : Gal(K/F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭.asIdeal ∧
      IsArithFrobAt (𝓞 F) σ 𝔓 := by
  obtain ⟨𝔓, h𝔓, hover⟩ := ArtinExamples.exists_above K 𝔭
  let _ : TopologicalSpace (𝓞 K) := ⊥
  have : DiscreteTopology (𝓞 K) := ⟨rfl⟩
  let _ : Fintype (𝓞 F ⧸ 𝔭.asIdeal) := Fintype.ofFinite _
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(K/F))
    𝔭.asIdeal 𝔓 (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 K ⧸ 𝔓))
  refine ⟨𝔓, σ, h𝔓, hover, fun x => ?_⟩
  rw [← Ideal.Quotient.eq, ← hover.over, Nat.card_eq_fintype_card]
  exact DFunLike.congr_fun hσ (Ideal.Quotient.mk 𝔓 x)

end FontaineMazurTheory.Checks.TateTwistExamples
