import GaussianModel.Foundations.Laurent.GaloisGroup.Basic
import GaussianModel.Foundations.CompactLieGroups.Defs

noncomputable section
namespace GaussianFoundations.Laurent.Cover
open Set Function
variable {R R' : Type} [OpField R] [OpField R'] {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] {Y Y' : Cover R G} {Z : Cover R H} {Γ : Subgroup (G × H)} {φ : R →ₒ R'}

theorem HasGroup.fst (h : (Y.prod Z).HasGroup Γ) : Y.HasGroup (Γ.map (.fst G H)) := (h.push _).of_iso prod_push_fst
theorem HasGroup.snd (h : (Y.prod Z).HasGroup Γ) : Z.HasGroup (Γ.map (.snd G H)) := (h.push _).of_iso prod_push_snd

end GaussianFoundations.Laurent.Cover
