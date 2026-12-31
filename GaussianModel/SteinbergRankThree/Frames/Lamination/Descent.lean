import GaussianModel.SteinbergRankThree.Surface.RationalFrames.Defs
import GaussianModel.SteinbergRankThree.Surface.Extension.GenericPoints
import GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings
noncomputable section
namespace SteinbergRankThree.Surface.Ext
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : HaarGroup} {P₀ P : Type} [MulAction G P₀] [MulAction G P]
  {S₀ : Surface K G P₀} {S : Surface Ω G P} (e : S₀.Ext S) {v : S.Var} {T T' : Frame Ω G P} {U U' : Frame K G P₀} {ψ : Profile G}

variable (T U) in
structure Restricts : Prop where
  width : U.width = T.width
  sites : U.sites = T.sites
  space : e.emb U.space = T.space
  K (x ψ) : e.emb (U.K x ψ) = T.K (e.pt x) ψ

variable (v) in
structure Faithful : Prop where
  const_eq : v.const = e.emb.range
  frames_eq : S.frames = e.frame '' S₀.frames
  isCopy {U U' : Frame K G P₀} : (U.map e.emb).IsCopy (U'.map e.emb) → U.IsCopy U'

variable {e}

namespace Restricts
variable (h : e.Restricts T U)
include h

theorem unique (k : e.Restricts T U') : U = U' := by
  have s := e.emb.eq_iff.1 (h.space.trans k.space.symm)
  have w := h.width.trans k.width.symm
  exact Frame.ext s (funext₂ fun _ _ => e.emb.eq_iff.1 ((h.K ..).trans (k.K ..).symm)) w
    (by simpa [s, w, U'.rk_space, U'.width_pos.ne'] using U.rk_space.symm) (h.sites.trans k.sites.symm)

end Restricts

end SteinbergRankThree.Surface.Ext
