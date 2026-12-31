import Motives.SquareRootCancellation.Statement
import Motives.AbelianVarieties.Weights.NumberField.GaloisGroup

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Motives.Galois
open NumberField Statement
open scoped Pointwise

abbrev Qbar := AlgebraicClosure ℚ

theorem lift_inertia {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (P : Ideal (𝓞 L)) [P.IsPrime] (σ : 𝓞 L ≃+* 𝓞 L)
    (h : ∀ x : 𝓞 K, σ (algebraMap _ _ x) - algebraMap _ _ x ∈ P) :
    ∃ g : Gal(L/K), ∀ x, σ (g • x) - x ∈ P := by
  let _ : TopologicalSpace (𝓞 L) := ⊥
  have : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  have fix (g : Gal(L/K)) (x : 𝓞 K) : g • algebraMap _ (𝓞 L) x = algebraMap _ _ x :=
    RingOfIntegers.ext (g.commutes (x : K))
  have : SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) :=
    ⟨fun g x y => by rw [Algebra.smul_def, Algebra.smul_def, smul_mul', fix]⟩
  have : ContinuousSMul Gal(L/K) (𝓞 L) := by
    refine continuousSMul_iff_stabilizer_isOpen.2 fun x => ?_
    convert stabilizer_isOpen_of_isIntegral (K := K) (x : L) using 1
    ext g
    exact RingOfIntegers.ext_iff
  have : Algebra.IsInvariant (𝓞 K) (𝓞 L) Gal(L/K) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (x : L)).2
      fun g => RingOfIntegers.ext_iff.1 (hx g)
    have : IsIntegral ℤ y :=
      IsIntegral.tower_bot (algebraMap K L).injective (hy ▸ x.isIntegral_coe)
    exact ⟨⟨y, this⟩, RingOfIntegers.ext hy⟩
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := 𝓞 K) (G := Gal(L/K)) P (P.comap σ) (by
      ext x
      exact ⟨fun hx => (P.sub_mem_iff_left hx).1 (h x), fun hx => (P.sub_mem_iff_right hx).1 (h x)⟩)
  let τ : 𝓞 L ≃+* 𝓞 L := (MulSemiringAction.toRingEquiv _ _ g).trans σ
  have hτ : P = P.map (τ : 𝓞 L →+* 𝓞 L) := by
    have : P.comap (τ : 𝓞 L →+* 𝓞 L) = P := by
      ext x
      change g • x ∈ P.comap σ ↔ _
      rw [hg, Ideal.smul_mem_pointwise_smul_iff]
    conv_rhs => rw [← this]
    exact (Ideal.map_comap_of_surjective _ τ.surjective _).symm
  let e : (𝓞 L ⧸ P) ≃ₐ[𝓞 K ⧸ P.under (𝓞 K)] (𝓞 L ⧸ P) :=
    AlgEquiv.ofRingEquiv (f := Ideal.quotientEquiv P P τ hτ) (by
      rintro ⟨x⟩
      refine Ideal.Quotient.eq.2 ?_
      change σ (g • algebraMap _ _ x) - _ ∈ P
      rw [fix]
      exact h x)
  obtain ⟨k, hk⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := Gal(L/K)) (P.under (𝓞 K)) P e
  refine ⟨g * k.1⁻¹, fun x => ?_⟩
  have : Ideal.Quotient.mk P (k.1 • k.1⁻¹ • x) = Ideal.Quotient.mk P (σ (g • k.1⁻¹ • x)) :=
    congr($hk (Ideal.Quotient.mk P (k.1⁻¹ • x)))
  rw [smul_inv_smul] at this
  rw [mul_smul]
  exact Ideal.Quotient.eq.1 this.symm

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [Algebra K Qbar]

variable {K}

theorem eq_of_sub_mem {S : Type} [CommRing S] [IsDomain S] {P : Ideal S} {x y : S} {m : ℕ}
    (hx : x ^ m = 1) (hy : y ^ m = 1) (hm : (m : S) ∉ P) (h : x - y ∈ P) : x = y := by
  have h1 := geom_sum₂_mul x y m
  rw [hx, hy, sub_self, mul_eq_zero, sub_eq_zero] at h1
  refine h1.resolve_left fun h1 => hm ?_
  have m0 : m ≠ 0 := by rintro rfl; simp at hm
  have h2 := congr(Ideal.Quotient.mk P $h1)
  simp only [map_sum, map_mul, map_pow, Ideal.Quotient.eq.2 h, geom_sum₂_self, map_zero] at h2
  rw [(((IsUnit.of_pow_eq_one hy m0).map _).pow _).mul_left_eq_zero] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h2)

end Motives.Galois
