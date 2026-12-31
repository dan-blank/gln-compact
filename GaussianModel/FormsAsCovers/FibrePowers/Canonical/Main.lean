import GaussianModel.FormsAsCovers.FibrePowers.Canonical.Uniqueness
import GaussianModel.FormsAsCovers.FibrePowers.Canonical.Extension

noncomputable section
namespace FormsAsCovers.Powers.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Topology

variable {K F Ω Ω' : Lin} [Tensor K] [Tensor F] [Tensor Ω] [Tensor Ω'] [Complete K] [Complete F] [Complete Ω] [Complete Ω'] {𝒲 : Ultrafilter ℕ} {J : Type} [Fintype J]
  {p : SitedFieldEmbedding F (FieldUltrapower 𝒲 K)} {b : SitedFieldEmbedding K Ω} {e : J → SitedFieldEmbedding F Ω} {b' : SitedFieldEmbedding K Ω'} {e' : J → SitedFieldEmbedding F Ω'}

variable (b e) in
def generated : SubField Ω := b.range ⊔ ⨆ j, (e j).range

variable (b e) in
def genBase : SitedFieldEmbedding K (generated b e).lin := b.codRestrict _ fun _ _ X => SubField.sup_left (b.range_self X)

variable (b e) in
def genCopy (j : J) : SitedFieldEmbedding F (generated b e).lin := (e j).codRestrict _ fun _ _ X => SubField.sup_right (SubField.mem_iSup j ((e j).range_self X))

omit [Complete Ω] [Fintype J] in
@[simp] theorem incl_genBase {ι : Type} [Finite ι] (C : K.Sub ι) : (generated b e).incl (genBase b e C) = b C := SitedFieldEmbedding.incl_codRestrict ..

omit [Complete Ω] [Fintype J] in
@[simp] theorem incl_genCopy {ι : Type} [Finite ι] (j) (X : F.Sub ι) : (generated b e).incl (genCopy b e j X) = e j X := SitedFieldEmbedding.incl_codRestrict ..

omit [Fintype J] [Complete Ω'] in
theorem generated_ext {σ τ : SitedFieldEmbedding (generated b e).lin Ω'} (base : ∀ {ι : Type} [Finite ι] (C : K.Sub ι), σ (genBase b e C) = τ (genBase b e C))
    (copy : ∀ {ι : Type} [Finite ι] (j) (X : F.Sub ι), σ (genCopy b e j X) = τ (genCopy b e j X)) : σ = τ := SitedFieldEmbedding.ext fun _ _ X => by
  have iff {ι : Type} [Finite ι] (X : (generated b e).lin.Sub ι) : (SubField.equalizer σ τ).image (generated b e).incl ((generated b e).incl X) ↔ σ X = τ X := by
    rw [← SubField.preimage_apply, SubField.preimage_image, SubField.equalizer_apply]
  refine (iff X).1 ((sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ C => ?_) (iSup_le fun j => (SitedFieldEmbedding.range_le _).2 fun _ _ Y => ?_) : generated b e ≤ _) (SubField.incl_mem _ X))
  exacts [incl_genBase (b := b) (e := e) C ▸ (iff _).2 (base C), incl_genCopy (b := b) (e := e) j Y ▸ (iff _).2 (copy j Y)]

end FormsAsCovers.Powers.Canonical
