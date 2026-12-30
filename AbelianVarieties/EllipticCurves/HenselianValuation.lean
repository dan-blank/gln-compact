import AbelianVarieties.EllipticCurves.MaximalUnramifiedSubfield
import ForMathlib.Compatibility.MemLp

namespace Map
open Polynomial IsLocalRing WeierstrassCurve
open scoped Classical
variable {F Ω Γ : Type*} [Field F] [Field Ω] [Algebra F Ω] [LinearOrderedCommGroupWithZero Γ]
  {w : Valuation Ω Γ} [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]

lemma mem_aroots_minpoly {x r : Ω} : r ∈ (minpoly F x).aroots Ω ↔ ∃ σ : Gal(Ω/F), σ x = r := by
  have : IsAlgClosure F Ω := ⟨‹_›, ‹_›⟩
  rw [mem_aroots, and_iff_right (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))]
  refine ⟨minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic x), ?_⟩
  rintro ⟨σ, rfl⟩
  simp [aeval_algEquiv]

variable (hmax : IsMaxUnram F w) (harch : ∀ c x : Ω, w c < 1 → x ≠ 0 → ∃ n, w c ^ n < w x)
include hmax harch

open IntermediateField in
lemma IsMaxUnram.mem_range {y : Ω}
    (hs : IsSeparable F y) (h : ∀ σ : Gal(Ω/F), σ y = y ∨ w (σ y) < w y) :
    y ∈ (algebraMap F Ω).range := by
  obtain rfl | h0 := eq_or_ne y 0
  · exact zero_mem _
  have hi := hs.isIntegral
  have := adjoin.finiteDimensional hi
  have := (isSeparable_adjoin_simple_iff_isSeparable F Ω).2 hs
  have hy : 0 < w y := by simpa [pos_iff_ne_zero]
  have key (α : F⟮y⟯) (α0 : α ≠ 0) : ∀ᶠ n in Filter.atTop, ∃ k, w α * w y ^ n = w (algebraMap F Ω k) := by
    have (σ : F⟮y⟯ →ₐ[F] Ω) : ∀ᶠ n in Filter.atTop, σ ≠ F⟮y⟯.val →
        w (σ (α * AdjoinSimple.gen F y ^ n)) < w α * w y ^ n := by
      obtain ⟨τ, hτ⟩ := (mem_aroots_minpoly (F := F) (x := y) (r := σ (AdjoinSimple.gen F y))).1 (by
        simp [minpoly.ne_zero hi, aeval_algHom_apply, aeval_gen_minpoly])
      obtain e | e := hτ ▸ h τ
      · exact .of_forall fun n hσ => (hσ ((adjoin.powerBasis hi).algHom_ext e)).elim
      obtain ⟨n, hn⟩ := harch (σ (AdjoinSimple.gen F y) / y) (α / σ α)
        (by rwa [map_div₀, div_lt_one₀ hy]) (by simpa)
      filter_upwards [Filter.eventually_ge_atTop n] with m hm _
      have := (pow_le_pow_right_of_le_one' (by rw [map_div₀, div_le_one₀ hy]; exact e.le) hm).trans_lt hn
      rwa [map_div₀, map_div₀, div_pow, div_lt_div_iff₀ (pow_pos hy _) (by simpa [pos_iff_ne_zero]),
        mul_comm, ← map_pow, ← map_pow, ← map_mul, ← map_mul] at this
    filter_upwards [Filter.eventually_all.2 this] with n hn
    refine ⟨Algebra.trace F _ (α * AdjoinSimple.gen F y ^ n), ?_⟩
    rw [trace_eq_sum_embeddings Ω, w.map_sum_eq_of_lt (Finset.mem_univ F⟮y⟯.val)
      fun σ hσ => by simpa using hn σ (by simpa using hσ)]
    simp
  refine hmax y hi fun G _ _ => ?_
  rw [show aeval y G = (aeval (AdjoinSimple.gen F y) G).1 from
    aeval_algebraMap_apply Ω (AdjoinSimple.gen F y) G]
  generalize aeval (AdjoinSimple.gen F y) G = α
  obtain rfl | e := eq_or_ne α 0
  · exact ⟨0, by simp⟩
  obtain ⟨n, ⟨k, hk⟩, k', hk'⟩ := ((key _ e).and (key 1 one_ne_zero)).exists
  refine ⟨k / k', ?_⟩
  rw [map_div₀, map_div₀, ← hk, ← hk']
  simp [h0]

end Map
