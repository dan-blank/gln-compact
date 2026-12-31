import GaussianModel.Foundations.Statement.Nullstellensatz.FlatExtensions
import GaussianModel.Foundations.Nullstellensatz.Symmetry.Main
import GaussianModel.Foundations.Nullstellensatz.Gates.FixedFields
import GaussianModel.Foundations.Nullstellensatz.Constants.BaseConstants
import GaussianModel.Foundations.Nullstellensatz.OrdinaryFields.Generation
import GaussianModel.Foundations.Nullstellensatz.OrdinaryFields.Embeddings

namespace GaussianFoundations.Nullstellensatz
open Galois Set Symmetry Constants

theorem lemma55 : FlatFamilyProperties := fun K _ _ rich E => by
  refine ⟨fun V B S c o h => .of_closure c o (closure_mono (by exact fun _ ⟨F, C, k⟩ => ⟨_, _, F.j, C, k⟩) h), fun V B => ⟨fun ⟨h, s⟩ => ?_, fun ⟨F, σ, e, f, m⟩ => ?_⟩,
    fun F => ⟨.trans, .trans rich, fun g => .of_comp F.j (.galois rich g)⟩⟩
  · let F := E.j.range ⊔ B.field
    obtain ⟨j, e⟩ := exists_fEmb_lift F.incl E.j fun _ _ X => F.exists_incl (SubField.sup_left (E.j.range_self X))
    exact ⟨⟨_, j⟩, F.incl, e, ⟨FlatTheory.generated F.incl (e ▸ h) fun _ X => e ▸ F.incl_mem X,
      .hasNoNewConstants_of_range_le (σ := F.incl) rich (by rw [e]; exact F.range_incl.le.trans (sup_le le_baseConstantPart (le_baseConstants_of_swaps s)))⟩,
      fun n a => by simpa using SubField.sup_right (B.mem_field n a)⟩
  refine ⟨?_, (SubField.Swaps.image σ f.same).mono (e ▸ (SubField.image_image ..).le) (Family.field_le.2 m)⟩
  choose B' q using fun n a => σ.range_apply.1 (m n a)
  obtain rfl := funext₂ q
  exact FlatTheory.congr (f.1.family B') (e ▸ (typeOver_image ..).symm)

end GaussianFoundations.Nullstellensatz
