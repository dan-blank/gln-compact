import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.UniqueBaseChange
import GaussianModel.FormsAsCovers.MainTheorem.Model.ConstantExtension
import GaussianModel.FormsAsCovers.SheavesAsTuples.ClosedExtension

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass FormsAsCovers.Powers
open Grand (Arith)
open Grand.Variety (Consts Serves emb)
open Grand.Volume (Exact const_iff)

variable {L : Lin} [World L] [Arith L] {F : CoverField L} [IsCover F] {K E : Type} [OpField K] [OpField E] [Consts K E] [Serves K E]

instance instExactRangeToLinEmb : Exact (emb K E).toLin.range := ⟨(hasProducts_iff.1 Products.out).1.image _, OpHom.sameConstants_iff.1 Serves.out⟩

theorem IsGeneric.of_change (c : Change (Op F.sqConsts.lin) (Op F.Sq) K E) : IsGeneric (emb K E).toLin.range ((toOp E).comp c.hom).toSitedFieldEmbedding := by
  refine .of_shadow (fun _ _ X x => ?_) fun a m x ε p => ?_
  · obtain ⟨X, rfl⟩ := F.sqConsts.exists_incl x
    have e : (emb K E).toLin.comp ((toOp K).comp c.j).toSitedFieldEmbedding = ((toOp E).comp c.hom).toSitedFieldEmbedding.comp (OpHom.ofFEmb F.sqConsts.incl).toSitedFieldEmbedding := by
      rw [OpHom.toLin, ← OpHom.toFEmb_comp, ← OpHom.toFEmb_comp]
      exact congrArg _ (DFunLike.ext _ _ fun a => congrArg (toOp E) ((congrArg (emb K E) (ofOp_toOp (c.j a))).trans (c.const a).symm))
    rw [OpHom.toFEmb_ofFEmb] at e
    exact (SitedFieldEmbedding.range_apply _).2 ⟨_, congr($e X)⟩
  obtain ⟨a, rfl⟩ := toOp_surjective a
  obtain ⟨a, rfl⟩ := (OpHom.range_toLin _).1 m
  obtain ⟨b, big, le⟩ := c.shadow a {x} ε p
  exact ⟨_, (const_iff _).2 ⟨b, rfl⟩, by simpa using big, by rw [OpHom.ofFEmb_toFEmb, OpHom.comp_apply, ← map_mul, OpHom.rank_map]; exact le x (by simp)⟩

end FormsAsCovers.Summit.Closed
