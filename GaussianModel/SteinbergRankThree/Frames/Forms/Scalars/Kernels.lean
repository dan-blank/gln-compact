import GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.Operators
import GaussianModel.SteinbergRankThree.Frames.Inclusions.ConstantMaps
import GaussianModel.SteinbergRankThree.Surface.Polarisation.Multiplicities
import GaussianModel.SteinbergRankThree.Surface.Extension.Basic

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter MeasureTheory Cuts Label.Source

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Y : Set G} {W : Set ℝ} {α β : Profile 𝔾} (c : Cutoff σ Y)

namespace Cutoff

def thick (β : Profile 𝔾) (t : ℝ) : Set G := c.Z ∩ {g | t ≤ β (onLeaf 1 g)}

theorem measurable_thick (β t) : MeasurableSet (c.thick β t) :=
  c.measurable.inter (measurableSet_le measurable_const (β.continuous.comp (continuous_onLeaf 1)).measurable)

theorem K_eq (F : Framing K) (l : Y ⊆ F.label.window) (h : tsupport β ⊆ c.V) :
    F.frame.K (point c.pt) β = ⨅ t, F.source.sub (LinearMap.ker (F.label.jetsOn (c.thick β t) c.pt t)) := by
  refine le_antisymm (le_iInf fun t => F.source.sub_mono fun s m => mem_cellKer.1 m 1 _ (one_smul ..) t _ (c.measurable_thick β t) fun _ => And.right) ?_
  refine le_trans (le_inf (iInf_le_of_le (0 : ℝ) (F.source.sub_le _)) le_rfl) ?_
  rw [← F.source.sub_iInf fun _ => .ker _, ← sub_sections_inf]
  refine F.source.sub_mono fun s m => mem_cellKer.2 fun u z e t Z n k => ?_
  obtain p | p := le_or_gt t 0
  · simp [jetsOn_of_nonpos p]
  refine mem_cellKer.1 ((F.label.mem_cellKer_indicator m.1 (one_smul ..) (c.measurable_thick β t) fun _ m => l (c.subset m.1)).2
    ((Submodule.mem_iInf _).1 m.2 t)) u z e t Z n fun g m => (Set.indicator_of_mem ?_ fun _ => t).ge
  obtain ⟨g', a, e⟩ := c.covered (h (subset_tsupport _ (p.trans_le (k g m)).ne'))
  exact ⟨g', ⟨a, (k g m).trans_eq (congrArg β e.symm)⟩, e⟩

end Cutoff

end SteinbergRankThree.Lam
