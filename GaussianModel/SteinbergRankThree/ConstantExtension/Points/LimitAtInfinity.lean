import GaussianModel.SteinbergRankThree.ConstantExtension.Points.Flatness
import GaussianModel.SteinbergRankThree.ConstantExtension.Defs
import GaussianModel.MaassForms.RichFields.CompositumEmbedding

namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter Topology

variable {L k K Ω Ω' : Lin} [World L] [Tensor k] [Tensor K] [Tensor Ω] [Tensor Ω'] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ι : Type}
  [Finite ι] {A : L.Sub ι} {S : Set Site} {ε : ℝ} {j : SitedFieldEmbedding k Ω} {j' : SitedFieldEmbedding k Ω'} {ξ : PartialFieldEmb N.field Ω} {ξ' : PartialFieldEmb N.field Ω'}

namespace Points

theorem eventually_le_of_spread {f : Z → ℝ} {n : ℕ} (h : ∀ z : Fin (n + 1) → Z, Spread z → ∑ a, f (z a) ≤ (n + 1) * ε) :
    ∀ᶠ z in cocompact Z, f z ≤ ε := by
  by_contra! k
  obtain ⟨u, large, far⟩ := Rules.exists_spread k
  refine (h (u ·) (far.comp_of_injective Fin.val_injective)).not_gt ?_
  simpa using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun (a : Fin (n + 1)) _ => large a

variable [HasCopies L]

theorem exists_test (a : N.field A) (s : S.Countable) (e : 0 < ε) : ∃ (w : ℕ) (Γ : L.Sub (Fin w × ι)), Neutral Γ ∧
    ∀ {Ω : Lin} [Tensor Ω] (ξ : PartialFieldEmb N.field Ω) {X}, On S X → ∀ᶠ z in cocompact Z, dist (rk (ξ (N.act z A) ⊓ X)) (rk (ξ Γ ⊓ X.right _) / w) ≤ ε := by
  obtain ⟨T, n, w, m, Γ, -, d, neutral, h⟩ := exists_presents N a s e
  refine ⟨w, Γ, neutral, fun ξ X o => ?_⟩
  have k z spread := (h ξ z spread).elim fun _ h => h.abs_sum_le (On.compl o d.symm)
  simp only [abs_le', ← Finset.sum_neg_distrib, Nat.card_fin, Fintype.card_fin, Nat.cast_succ] at k
  filter_upwards [eventually_le_of_spread (f := fun z => rk (ξ (N.act z A) ⊓ X) - _) fun z h => (k z h).1,
    eventually_le_of_spread (f := fun z => -(rk (ξ (N.act z A) ⊓ X) - _)) fun z h => (k z h).2] with z a b using abs_le'.2 ⟨a, b⟩

theorem tendsto_dist (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → ∃ C, ξ X = j C ∧ ξ' X = j' C) (a : N.field A) (X : k.Sub ι)
    {I : Type} {l : Filter I} {z z' : I → Z} (far : Tendsto z l (cocompact Z)) (far' : Tendsto z' l (cocompact Z)) :
    Tendsto (fun i => dist (rk (ξ (N.act (z i) A) ⊓ j X)) (rk (ξ' (N.act (z' i) A) ⊓ j' X))) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨S, s, o⟩ := exists_on X
  obtain ⟨w, Γ, neutral, test⟩ := exists_test (ε := ε / 3) a s (by positivity)
  obtain ⟨C, c, c'⟩ := h neutral
  filter_upwards [far.eventually (test ξ (j.on o)), far'.eventually (test ξ' (j'.on o))] with i x y
  simp only [c, c', ← Lax.map_right, ← Hom.map_inf, Emb.rk_eq] at x y
  rw [Real.dist_0_eq_abs, abs_dist]
  exact (dist_triangle_right ..).trans_lt ((add_le_add x y).trans_lt (by linarith))

end Points

namespace Enlargement
variable [Complete k] (𝓔 : Enlargement N k K)

theorem rk_act_inf (z) (a : N.field A) (X : k.Sub ι) : rk (𝓔.old (N.act z A) ⊓ 𝓔.const X) = rk (𝓔.old A ⊓ 𝓔.const X) := by
  rw [← (𝓔.act z).rk_eq (𝓔.old A ⊓ _), Hom.map_inf, 𝓔.act_original z a, 𝓔.act_const]

variable [HasCopies L]

theorem tendsto_test (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → ξ X = j (𝓔.base X)) (a : N.field A) (X : k.Sub ι) :
    Tendsto (fun z => rk (ξ (N.act z A) ⊓ j X)) (cocompact Z) (𝓝 (rk (𝓔.old A ⊓ 𝓔.const X))) :=
  (tendsto_const_nhds.congr fun z => (𝓔.rk_act_inf z a X).symm).congr_dist <|
    Points.tendsto_dist (fun _ _ _ n => ⟨_, 𝓔.eq_const_base n, h n⟩) a X tendsto_id tendsto_id

end Enlargement
end SteinbergRankThree.Constants
