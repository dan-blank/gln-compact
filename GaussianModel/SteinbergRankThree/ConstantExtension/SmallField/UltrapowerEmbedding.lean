import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Defs
import GaussianModel.MaassForms.RichFields.CompositumEmbedding
import GaussianModel.MaassForms.RichFields.UltraproductSubfields
import GaussianModel.MaassForms.RichFields.SubfieldConstants

namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology

variable {L k k' K K' Ω : Lin} [World L] [Tensor k] [Complete k] [Tensor k'] [Complete k'] [Tensor K] [Tensor K'] [Tensor Ω]
  {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {𝔽 : SmallField N} {ι I : Type} [Finite ι] {𝒰 : Ultrafilter I} {A : L.Sub ι}

namespace Enlargement
variable (𝓔 : Enlargement 𝔽 k K)

noncomputable def baseFieldEmbedding : SitedFieldEmbedding 𝔽.field.lin K := 𝓔.old.toSitedFieldEmbedding

@[simp] theorem baseFieldEmbedding_apply (X : 𝔽.field.lin.Sub ι) : 𝓔.baseFieldEmbedding X = 𝓔.old (𝔽.field.incl X) := rfl

end Enlargement

namespace IsFlat
variable [Complete K] [Complete K'] [Complete Ω] (flat : IsFlat 𝔽) (𝓔 : Enlargement 𝔽 k K)
include flat

omit flat in
private theorem exists_embedding_const_and_field (j : SitedFieldEmbedding k Ω) (ξ : PartialFieldEmb 𝔽.field Ω)
    (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, 𝔽.field A → ∀ X, rk (ξ A ⊓ j X) = rk (𝓔.old A ⊓ 𝓔.const X)) :
    ∃ i : SitedFieldEmbedding K Ω, (∀ {ι : Type} [Finite ι] (X : k.Sub ι), i (𝓔.const X) = j X) ∧
      ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, 𝔽.field A → i (𝓔.old A) = ξ A := by
  obtain ⟨τ, const, old⟩ := (𝓔.const.transfer j).exists_sup (ξ.comp 𝓔.old.symm fun _ _ _ => 𝓔.old.symm_mem) <| by
    intro ι _ A X a x
    obtain ⟨A, m, rfl⟩ := 𝓔.old.range_apply.1 a; obtain ⟨X, rfl⟩ := 𝓔.const.range_apply.1 x
    simpa [m] using h m X
  exact ⟨τ.after (.id K) fun _ _ _ => 𝓔.generate.ge trivial, fun X => (const (𝓔.const.range_self X)).trans (by simp),
    fun a => (old (𝓔.old.range_self a)).trans (by simp [a])⟩

theorem exists_of_conjugate (j : SitedFieldEmbedding k Ω) (ξ : PartialFieldEmb 𝔽.field Ω) (ρ : Z → SitedFieldEmbedding Ω Ω)
    (base : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, 𝔽.field X → Neutral X → ξ X = j (𝓔.base X))
    (const : ∀ {ι : Type} [Finite ι] (z) (X : k.Sub ι), ρ z (j X) = j X)
    (old : ∀ {ι : Type} [Finite ι] (z) {A : L.Sub ι}, 𝔽.field A → ρ z (ξ A) = ξ (N.act z A)) :
    ∃ i : SitedFieldEmbedding K Ω, (∀ {ι : Type} [Finite ι] (X : k.Sub ι), i (𝓔.const X) = j X) ∧
      ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, 𝔽.field A → i (𝓔.old A) = ξ A :=
  exists_embedding_const_and_field 𝓔 j ξ fun _ _ A a X => tendsto_nhds_unique
    (tendsto_const_nhds.congr fun z => by rw [← (ρ z).rk_eq (ξ A ⊓ _), Hom.map_inf, const, old z a]) (flat.tendsto 𝓔 j ξ base a X)

variable {𝓔} {ξ : PartialFieldEmb 𝔽.field k} {z : I → Z} {e : SitedFieldEmbedding K (FieldUltrapower 𝒰 k)}

end IsFlat
end SteinbergRankThree.Constants.Small
