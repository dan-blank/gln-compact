import GaussianModel.SteinbergRankThree.Frobenius.Lattices.ApproximateIsomorphism
import GaussianModel.SteinbergRankThree.Frobenius.Lattices.GaussPoints
import GaussianModel.SteinbergRankThree.Frobenius.Lattices.Reduction
import GaussianModel.RankTwo.Foundations.SampledSystems.Product
import GaussianModel.RankTwo.Foundations.SampledSystems.Product

namespace SteinbergRankThree.Frobenius.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}

section
variable {Ω : Lin} [Tensor Ω] {V : Set Site} {S : Ω.Sub (Unit ⊕ Unit)} {A A' M J : Ω.Sub Unit}

theorem pow_sum_unit {L : Lin} (M : L.Sub Unit) : M.pow (Unit ⊕ Unit) = M.prod M := by
  ext; simp [Unique.forall_iff]

theorem relSymm_inf_pow : (S ⊓ M.pow _).relSymm = S.relSymm ⊓ M.pow _ := rel_ext fun _ _ => by simp [pow_sum_unit, and_comm]

private theorem excess_image_eq_excess_preimage₅ {ι κ : Type} [Finite ι] [Finite κ] (f : Ω.Map ι κ) (X Y) : exc (f.image X) Y = exc X (f.preimage Y) := by
  have k := f.rk_exact (X ⊓ f.preimage Y)
  rw [f.image_inf_preimage, inf_assoc, ← f.preimage_inf, inf_bot_eq] at k
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [f.rk_exact X]

theorem excess_relImage_inf_pow_eq_mul (s : On V S) (a : On V A) (a' : On V A') (m : On Vᶜ M) (j : On Vᶜ J) :
    exc ((S ⊓ M.pow _).relImage (A ⊔ J)) (A' ⊔ J) = exc (S.relImage A) A' * exc M J := by
  have k (S : Ω.Sub (Unit ⊕ Unit)) (A A') : exc (S.relImage A) A' = exc S (A.prod A') - exc S (A.prod ⊤) := by
    rw [relImage, ← Lin.Map.image_ofMat, excess_image_eq_excess_preimage₅]; simp [Lin.Sub.prod, excess_eq_rank_sub_rank_inf₂, inf_comm _ S, inf_assoc]
  rw [k, k, sub_mul, ← excess_inf_sup_pow s (by sites) m j, ← excess_inf_sup_pow s (by sites) m j, pow_sum_unit J, ← Lin.Sub.prod_sup, ← Lin.Sub.prod_sup, top_sup_eq]

variable [ValuedField Ω] {Y Γ : Ω.Mod Unit}

theorem relImage_mul_lat (s : On V S) (y : Lies V Y) (m : On Vᶜ M) : (sub (S ⊓ M.pow _)).relImage (Y * lat M) = (sub S).relImage Y * lat M := by
  rw [mul_comm (relImage ..), mul_eq_smul (lat M), smul_relImage, lat_smul, mul_lat, pow_sum_unit]
  simp only [pow_unit, span_lat]
  ext; simp only [Hom.map_inf, Lax.map_prod, mem_relImage, rel_inf, rel_prod, Lin.Sub.mem_inf]; aesop

theorem gens_mul_lat (c : Lies V Γ) (y : Lies V Y) (a : On V A) (m : On Vᶜ M) (j : On Vᶜ J) :
    gens (Γ * lat M) (Y * lat M ⊔ sub (A ⊔ J)) = gens Γ (Y ⊔ sub A) * exc M J :=
  tendsto_nhds_unique (tendsto_gens ..) <| ((tendsto_gens ..).mul_const _).congr fun t => by
    rw [sup_right_comm (Y * _), ← twist_mul, ← sup_mul_eq, mul_comm Γ, mul_comm _ (lat M), sup_comm A, len_mul_target .., lat_sup_sub, sup_right_comm]
    ring

end

variable (η : Valuation 𝒞 x) {V : Set Site} {S : K.Sub (Unit ⊕ Unit)} {N N' M : K.Sub Unit} {A A' J : 𝓕.Fn.Sub Unit} {Λ Λ' Λ₀ Γ E : η.L.Mod Unit}
  {b c e δ ε κ : ℝ}

structure Carries (S : K.Sub (Unit ⊕ Unit)) (A A' : 𝓕.Fn.Sub Unit) (Λ₀ Γ : η.L.Mod Unit) (e : ℝ) : Prop where
  source : Λ₀ ≤ (sub (η.old S)).relPreimage Γ
  target : (sub (η.old S)).relImage Λ₀ ≤ Γ
  onto (g) : gens (η.modAt g Γ) (η.modAt g ((sub (η.old S)).relImage Λ₀) ⊔ sub (η.embAt g A')) ≤ e
  preimage : exc ((𝓕.const S).relPreimage A') A ≤ e
  image : exc ((𝓕.const S).relImage A) A' ≤ e

variable {η}

theorem Carries.mul (h : η.Carries S A A' Λ₀ Γ e) (s : On V S) (a : On V A) (a' : On V A') (l : Lies V Λ₀) (c : Lies V Γ) (m : On Vᶜ M) (j : On Vᶜ J) :
    η.Carries (S ⊓ M.pow _) (A ⊔ J) (A' ⊔ J) (Λ₀ * lat (η.old M)) (Γ * lat (η.old M)) (e * exc (𝓕.const M) J) := by
  have u : η.old (S ⊓ M.pow _) = η.old S ⊓ (η.old M).pow _ := by simp
  have v : 𝓕.const (S ⊓ M.pow _) = 𝓕.const S ⊓ (𝓕.const M).pow _ := by simp
  have s' := η.old.on s; have m' := η.old.on m
  have im := relImage_mul_lat s' l m'
  have p := exc_nonneg (𝓕.const M) J
  refine ⟨?_, ?_, fun g => ?_, ?_, ?_⟩
  · rw [u, ← relImage_relSymm, ← Hom.map_relSymm, relSymm_inf_pow, relImage_mul_lat (Class.relSymm _ s') c m', Hom.map_relSymm, relImage_relSymm]
    gcongr; exact h.source
  · rw [u, im]; gcongr; exact h.target
  · grw [u, im, modAt_mul, modAt_mul, modAt_lat, Hom.map_sup (η.embAt g).toHom,
      gens_mul_lat (V := V) (by simpa) ((η.lies_modAt g).2 (by sites)) (by simpa) (by simpa) (by simpa), Emb.excess_hom_eq, h.onto]
  · grw [v, ← relImage_relSymm, relSymm_inf_pow, excess_relImage_inf_pow_eq_mul (Class.relSymm _ (𝓕.const.on s)) a' a (𝓕.const.on m) j, relImage_relSymm, h.preimage]
  · grw [v, excess_relImage_inf_pow_eq_mul (𝓕.const.on s) a a' (𝓕.const.on m) j, h.image]

end
end SteinbergRankThree.Frobenius.Valuation
