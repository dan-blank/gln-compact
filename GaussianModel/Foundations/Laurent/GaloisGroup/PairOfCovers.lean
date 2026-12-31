import GaussianModel.Foundations.Laurent.GaloisGroup.Basic
import GaussianModel.Foundations.CompactLieGroups.Defs

noncomputable section
namespace GaussianFoundations.Laurent.Cover
open Set Function
variable {R R' : Type} [OpField R] [OpField R'] {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] {Y Y' : Cover R G} {Z : Cover R H} {Γ : Subgroup (G × H)} {φ : R →ₒ R'}

theorem iso_iff_reduces : Y ≋ Y' ↔ (Y.prod Y').Reduces (diagSub G) := by
  obtain ⟨f, h⟩ := Y.exists_hom; obtain ⟨f', k⟩ := Y'.exists_hom
  refine ⟨fun i => (h.prod (h.of_iso i)).hasGroup.1.mono (fun _ ⟨_, e⟩ => e ▸ rfl) isClosed_diagSub, fun r => ?_⟩
  obtain ⟨g, e⟩ := (h.prod k).hasGroup.2 r
  refine (h.conj g.1).iso ?_
  convert k.conj g.2 using 1; ext d; exact e _ ⟨d, rfl⟩

theorem HasGroup.iso_iff {Γ} (h : (Y.prod Y').HasGroup Γ) : Y ≋ Y' ↔ ConjLE Γ (diagSub G) :=
  iso_iff_reduces.trans (h.reduces_iff.trans (and_iff_right isClosed_diagSub))

theorem HasGroup.fst (h : (Y.prod Z).HasGroup Γ) : Y.HasGroup (Γ.map (.fst G H)) := (h.push _).of_iso prod_push_fst
theorem HasGroup.snd (h : (Y.prod Z).HasGroup Γ) : Z.HasGroup (Γ.map (.snd G H)) := (h.push _).of_iso prod_push_snd

end GaussianFoundations.Laurent.Cover
