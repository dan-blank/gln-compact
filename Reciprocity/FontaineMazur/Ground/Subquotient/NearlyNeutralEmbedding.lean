import Reciprocity.FontaineMazur.Ground.Subquotient.Existence
import Reciprocity.FontaineMazur.Ground.Subquotient.LatticeAmplification
import Reciprocity.FontaineMazur.Ground.Subquotient.DualSubquotient
import Reciprocity.FontaineMazur.Ground.Subquotient.Opposite
import Reciprocity.FontaineMazur.Ground.Limit.CopiesInLimit

noncomputable section

open Filter Topology MetricLattice

namespace FontaineMazurTheory

variable {Λ Λ' : DepthSpace}

namespace Scales

variable {ι : Type} (c : Scales ι) {Λs : ι → DepthSpace} {D : c.DepthLimit Λs Λ'} {A : ∀ i, Bundle (Λs i)}
  {G : ∀ i, Ground (Λs i)} {A' : Bundle Λ'} {G' : Ground Λ'}

structure NearlyNeutral (e : ∀ i, Subquotient (A i) (G i).toBundle) : Prop where
  side : (∀ i, (e i).sub ⊥ = ⊥) ∨ ∀ i, (e i).sub ⊤ = ⊤
  shift : ∀ i, (e i).shift = 0
  dim : ∀ i, (A i).dim = 1
  small : Tendsto (fun i => (⊤ : (A i).Sub).deg / c.factor i) c.filter (𝓝 0)

variable {c} {e : ∀ i, Subquotient (A i) (G i).toBundle}

theorem NearlyNeutral.slopesVanish (h : c.NearlyNeutral e) : c.SlopesVanish A := by
  intro ε pos
  filter_upwards [eventually_le_of_tendsto_div h.small pos,
    eventually_ge_of_tendsto_div h.small (neg_neg_of_pos pos)] with i le ge
  refine ⟨ge, fun S hS => le_of_mul_le_mul_left ?_ (e i).ratio_pos⟩
  have h₁ := Bundle.IsNeutral.deg_nonpos ((e i).finDeg_sub.2 hS)
  have h₂ := (e i).deg_sub .top
  rw [(e i).deg_sub hS] at h₁
  rw [h.shift] at h₁ h₂
  rcases h.side with side | side
  · rw [side, Bundle.Sub.deg_bot] at h₁
    linarith [mul_pos (e i).ratio_pos (mul_pos pos (c.factor_pos i))]
  · rw [side, Bundle.IsNeutral.deg_top] at h₂
    linarith [mul_le_mul_of_nonneg_left le (e i).ratio_pos.le]

theorem NearlyNeutral.nonempty_embedding_of_bot (h : c.NearlyNeutral e) (bot : ∀ i, (e i).sub ⊥ = ⊥)
    (M : c.BundleLimit D A A') (L : c.GroundLimit D G G') : Nonempty (Embedding A' G'.toBundle) := by
  obtain ⟨ε, pos, small, -⟩ := c.exists_diagonal_pos (p := fun _ _ => True) (by simp)
  exact (NearEmbedding.exists_embedding
    (fun i => (Ground.nonempty_nearEmbedding (e i) (bot i) (h.shift i) (h.dim i) (pos i)).some) M L.toBundleLimit
    (by simpa using small.const_mul 4) h.dim (fun i => (G i).dim_eq) (by simpa using h.small)).nonempty

theorem NearlyNeutral.isTame (h : c.NearlyNeutral e) : c.IsTame A := h.slopesVanish.isTame (.of_forall fun i => (h.dim i).le)

theorem NearlyNeutral.nonempty_embedding (h : c.NearlyNeutral e) (M : c.BundleLimit D A A')
    (L : c.GroundLimit D G G') : Nonempty (Embedding A' G'.toBundle) := by
  rcases h.side with bot | top
  · exact h.nonempty_embedding_of_bot bot M L
  have := h.isTame
  choose f _ shift hf using fun i => (e i).exists_dual (A i).dual (G i).dual.toDual
  obtain ⟨M', -⟩ := M.exists_dual (fun i => (A i).dual) A'.dual
  obtain ⟨L', -⟩ := L.exists_dual (fun i => (G i).dual) G'.dual
  have bot (i) : (f i).sub ⊥ = ⊥ := by simpa [top] using hf i ⊤
  have k : c.NearlyNeutral f := ⟨.inl bot, by simp [shift, h.shift], by simp [h.dim],
    by simpa only [fun i => (A i).dual.deg_top, neg_div, neg_zero] using h.small.neg⟩
  obtain ⟨m⟩ := k.nonempty_embedding_of_bot bot M' L'
  exact (m.exists_dual A'.dual.symm G'.dual.toDual.symm).nonempty

end Scales

end FontaineMazurTheory
