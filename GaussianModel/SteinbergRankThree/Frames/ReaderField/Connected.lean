import GaussianModel.SteinbergRankThree.Frames.TightSystems.LeastDegree.Defs
import GaussianModel.SteinbergRankThree.Frames.Lamination.Ultrapower
import GaussianModel.SteinbergRankThree.Lamination.Cells.Grids
import GaussianModel.SteinbergRankThree.Surface.Extension.GenericPoints

namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology

theorem exists_var_connected {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] (S : Surface Ω G P) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (_ : IsRich Ω') (P' : Type) (_ : MulAction G P') (S' : Surface Ω' G P') (e : S.Ext S') (v : S'.Var),
      v.const = e.emb.range ∧ v.frames = S'.frames ∧ S'.frames = e.frame '' S.frames ∧
        (∀ T U : Frame Ω G P, (T.map e.emb).IsCopy (U.map e.emb) → T.IsCopy U) ∧
        ∀ s ⊆ S.frames, HasConnectedFamily s → HasConnectedFamily v.frames := by
  obtain ⟨𝒰, le⟩ := exists_ultrafilter_le S.generic
  obtain ⟨S', e, emb, -, fr, K⟩ := S.exists_ultrapower₄ 𝒰
  refine ⟨_, _, _, inferInstance, _, _, S', e, ⟨e.ground S.ground, id, Ground.generic_iff.2 ?_⟩, rfl, fr.symm, fr,
    fun _ _ => by rw [emb]; exact .of_udiag, fun s l ⟨T, m, h⟩ =>
    ⟨fun w => e.frame (T w), fun w p => ⟨⟨_, l (m w p).1, rfl⟩, (e.width_eq (l (m w p).1)).trans (m w p).2⟩,
      fun n => (h n).imp fun c h w p x => by simp [K, h w p]⟩⟩
  rintro k U ψ _ f ⟨X, -, rfl⟩ y
  choose T m r using fun i => (f i).1
  obtain rfl := funext r
  have lim (T : Frame Ω G P) (x : P → P) (ψ) : HasLim fun i => T.K (x i) ψ := .of_on T.countable fun _ => T.on_K ..
  have t (y : P → P) : Tendsto (fun x => exc (Frame.block T ψ (y x)) X) 𝒰 (𝓝 (exc (Frame.block (fun i => e.frame (T i)) ψ y) (e.emb X))) := by
    simpa [emb, Frame.block, K] using tendsto_exc_ultralimit 𝒰 (fun x => Lin.Sub.pi fun i => (T i).K (y x) (ψ i)) fun _ => X
  refine le_of_forall_pos_le_add fun ε p => le_of_tendsto_of_tendsto (t y) ((t _).add_const ε) (le ?_)
  exact mem_iInf_of_mem k <| mem_iInf_of_mem T <| mem_iInf_of_mem ψ <| mem_iInf_of_mem (fun i => (e.fits_iff (m i)).1 (f i).2) <|
    mem_iInf_of_mem X <| mem_iInf_of_mem ε <| mem_iInf_of_mem p fun _ h => h _

end SteinbergRankThree.Surface
