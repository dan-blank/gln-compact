import GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ModelLabels

noncomputable section

namespace FormsAsCovers.Summit.Source.Small

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Set FormsAsCovers.Summit.Diagonal.True
open Grand.Variety hiding Term
open scoped Pointwise

variable {d e : ℕ}

abbrev _root_.FormsAsCovers.Summit.Source.same (W : Source e) : W.Hom W := .ofMaps (σ := .id _) (e := .id _)
  ⟨id, fun _ _ => rfl, fun j => ⟨j, _, _, Cover.Model.maps_id _, fun _ => rfl, fun _ => rfl⟩⟩ Function.injective_id fun A m => ⟨A, m, rfl⟩

def incl {W : Source e} (C : W.Small) {W' : Source d} (f : W.Hom W') : C.Field f →ₒ W.F := emb (C.Field W.same) W.F

theorem change_incl {W : Source e} (C : W.Small) {W' : Source d} (f : W.Hom W') (a) : f.change.hom (C.incl f a) = emb (C.Field f) W'.F a :=
  DFunLike.congr_fun (f := f.change.hom.comp (C.incl f)) (Laurent.Generates.ext C.𝒮.generates fun
    | .inl a => (congrArg _ (C.emb_compatibility W.same a)).trans ((f.change_emb _).trans (.trans (congrArg _ (Op.graph_inj.1 (by simp))) (C.emb_compatibility f a).symm))
    | .inr ψ => (congrArg _ (C.emb_x W.same ψ)).trans ((f.change_x _).trans (C.emb_x f ψ).symm)) a

end FormsAsCovers.Summit.Source.Small
