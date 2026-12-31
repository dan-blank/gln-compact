import GaussianModel.LanglandsGroup.Transfer
import GaussianModel.LanglandsGroup.AmbientFields.Main
import GaussianModel.LanglandsGroup.Germs.FieldOfGerms
import GaussianModel.LanglandsGroup.Constants.Closure

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter SteinbergRankThree.Constants.Small Germs
open SteinbergRankThree (SmallField)

theorem Germs.closed {L k K : Lin} [World L] [HasCopies L] [Tensor k] [Complete k] [IsRich k] [Tensor K] [Complete K] {Θ : Integers.Theta L} {Z : Flow}
    {N : Cover Θ Z} {𝔽 : SmallField N} (flat : IsFlat 𝔽) (large : Constants.Interpolates 𝔽) (𝓔 : Enlargement 𝔽 k K) {H : Host 𝔽} {i : SitedFieldEmbedding K H.L}
    (h : ∀ ⦃ι : Type⦄ [Finite ι], (∀ X : k.Sub ι, Neutral (i (𝓔.const X))) ∧ ∀ X : L.Sub ι, H.emb X = i (𝓔.old X))
    (all : H.N.field = constants H.L ⊔ H.emb.range) (closed : IsClosure (⊤ : SubField k) ⊤) : IsClosure (⊤ : SubField K) ⊤ := by
  let j := i.comp 𝓔.const
  have lo : H.emb.range ⊓ constants H.L ≤ j.range := fun ι _ X ⟨m, n⟩ => by
    obtain ⟨X, x, rfl⟩ := H.emb.range_apply.1 m
    have fix z : N.act z X = X := (H.contains.onto z).elim fun u e =>
      (H.emb.eq_iff (𝔽.act_mem z x) x).1 (by rw [← e, ← H.contains.act u x, H.N.act.const u n])
    rw [(@h ι _).2, 𝓔.eq_const_base x (Constants.neutral_of_compact (𝔽.le x) isCompact_singleton fun _ => fix _)]; exact j.range_self _
  obtain ⟨c, -, a, b⟩ := (large.isBase H.contains).exists_closure H.absolute all.le lo (j.range_le.2 fun ι _ => (@h ι _).1) j.rich_range
  obtain rfl : c = j.range := ((closed.image j).le a.1).antisymm (Constants.le_of_galois a.1)
  have e : SubField.image i ⊤ = j.range ⊔ H.emb.range := by
    rw [← 𝓔.generate, SubField.image_sup]
    congr 1 <;> ext ι <;> simp [j, PartialFieldEmb.range_apply, (@h ι _).2]
  exact .of_image i (e ▸ b) ⟨𝓔.const.rich_range.packings.mono le_top, (flat.swaps 𝓔).mono le_top le_rfl⟩

end LanglandsGroupTheory
