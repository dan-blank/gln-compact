import GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.FiniteTest
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.Continuity
import GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.CoverSquare
import GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Atlas

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology NumberField Fibres Robustness

namespace Counted.Atlas
variable {P : Type} {d : ℕ} [Meets d P] {W : Counted P} (A : W.Atlas) {φ : ℕ → ℕ} (h : StrictMono φ)

def reindexAtlas : W.Atlas where
  piece := A.piece ∘ φ
  mono := A.mono.comp h.monotone
  base l := A.base (h.monotone l)
  dense ψ ε z := (A.dense ψ ε z).imp fun n => .imp fun _ => .imp_left (A.mono (h.id_le n) ·)

def toSubsequenceAtlas : A.model.Hom (A.reindexAtlas h).model (· ∘ id) where
  isPull := ⟨fun p => .inl ⟨p, fun _ => rfl⟩, id⟩
  change := .id ..
  exp n := (Submodule.inclusion (A.mono (h.id_le n))).toAddMonoidHom
  maps n := ⟨fun _ => (Source.Piece.x ..).trans (Eq.symm (Source.Piece.x ..)), (A.base (h.id_le n)).congr fun _ => (Set.image_id _).symm⟩
  val _ _ := rfl
  weak := ⟨1, one_pos, by simp⟩

end Counted.Atlas

end FormsAsCovers.Summit
