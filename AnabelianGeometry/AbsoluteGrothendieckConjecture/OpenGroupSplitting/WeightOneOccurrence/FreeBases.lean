import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Setting

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

variable {p : ℕ} [Fact p.Prime]

theorem free_of_top {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup V)) (hb : IsFreeProPBasis p (⊤ : Subgroup V) R b) :
    IsFreeProPBasis p V R fun i => (b i : V) := by
  intro P _ _ hP a
  obtain ⟨f, ⟨hfl, hfb⟩, hfu⟩ := hb P hP a
  have hc : Continuous fun v : V => (⟨v, Subgroup.mem_top v⟩ : (⊤ : Subgroup V)) :=
    continuous_id.subtype_mk _
  refine ⟨f.comp (Subgroup.topEquiv (G := V)).symm.toMonoidHom, ⟨?_, fun i => ?_⟩, ?_⟩
  · exact hfl.comp_continuous hc
  · have : (Subgroup.topEquiv (G := V)).symm (b i : V) = b i := Subtype.ext rfl
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this, hfb]
  · rintro g ⟨hgl, hgb⟩
    have hgf : g.comp (Subgroup.topEquiv (G := V)).toMonoidHom = f :=
      hfu _ ⟨hgl.comp_continuous continuous_subtype_val, fun i => hgb i⟩
    ext v
    have := congrArg (fun t : (⊤ : Subgroup V) →* P => t ⟨v, Subgroup.mem_top v⟩) hgf
    show g v = f ⟨v, Subgroup.mem_top v⟩
    simpa using this

end AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence
