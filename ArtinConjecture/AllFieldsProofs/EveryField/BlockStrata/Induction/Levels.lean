import ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Induction.Defs
import ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.RestrictedSystems
import ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.ParabolicLinearAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem isCompactOpenSubgroupAt_lvl (T : Set (Pl K)) {m : ℕ} (hm : m ≠ 0) : IsCompactOpenSubgroupAt T (lvl (M := M) T m) := by
  have : NeZero m := ⟨hm⟩
  have hJ (g : GA K M) : part T g ∈ lvl (M := M) T m ↔ part T g ∈ cong m K M :=
    ⟨fun ⟨_, h, e⟩ => e ▸ Lc.part_mem_cong _ h, fun h => ⟨_, h, by simp [part_part]⟩⟩
  refine ⟨Lc.isCompact_cong.image (Lc.continuous_part _), ?_, by rintro _ ⟨g, -, rfl⟩; simp [part_part]⟩
  convert (Lc.isOpen_cong (p := m) (K := K) (N := M)).preimage (Lc.continuous_part T) using 1
  exact Set.ext hJ

theorem lvl_normal (T : Set (Pl K)) {m : ℕ} (hm : m ≠ 0) :
    ((lvl (M := M) T m).subgroupOf (lvl T 1)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, ey⟩ := Subgroup.mem_subgroupOf.1 hn
  obtain ⟨_, ⟨x, _, rfl⟩, ex⟩ := g.2
  refine Subgroup.mem_subgroupOf.2 ⟨_, ⟨x * y * x⁻¹, (MonoidHom.normal_ker _).conj_mem y hy x, rfl⟩, ?_⟩
  simp only [map_mul, map_inv, ey, ex, Subgroup.coe_mul, Subgroup.coe_inv]

end ArtinAllFieldsProofs.StrataBlockAnnihilation
