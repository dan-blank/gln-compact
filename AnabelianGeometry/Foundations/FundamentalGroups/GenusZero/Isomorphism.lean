import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.IntertwiningSteps

noncomputable section

namespace PadicSections
namespace G
namespace CompatiblePairsIso

variable {G E E' : Type} [Group G] [Group E] [Group E'] [TopologicalSpace E] [TopologicalSpace E']

private lemma uniq (π : E →* G) (π' : E' →* G) (be0 : π.ker ≃ₜ* π'.ker)
    (hz : ∀ z : π'.ker, (∀ y : π'.ker, z * y = y * z) → z = 1) (e : E) (a b : E')
    (ha : π' a = π e) (hb : π' b = π e) (hca : Nf0SL2.IntertwinesConjugation₂ π π' be0 e a)
    (hcb : Nf0SL2.IntertwinesConjugation₂ π π' be0 e b) : a = b := by
  have hk : b⁻¹ * a ∈ π'.ker := by simp [MonoidHom.mem_ker, ha, hb]
  have hc := hz ⟨b⁻¹ * a, hk⟩ ?_
  · have h1 : b⁻¹ * a = 1 := congrArg Subtype.val hc
    exact (inv_mul_eq_one.mp h1).symm
  · intro y
    obtain ⟨x, rfl⟩ := be0.surjective y
    have hn : e * (x : E) * e⁻¹ ∈ π.ker := π.normal_ker.conj_mem _ x.2 e
    have ea := hca x ⟨_, hn⟩ rfl
    have eb := hcb x ⟨_, hn⟩ rfl
    have hab : a * (be0 x : E') * a⁻¹ = b * (be0 x : E') * b⁻¹ := ea.symm.trans eb
    apply Subtype.ext
    show b⁻¹ * a * (be0 x : E') = (be0 x : E') * (b⁻¹ * a)
    rw [show b⁻¹ * a * (be0 x : E') = b⁻¹ * (a * (be0 x : E') * a⁻¹) * a by group, hab]
    group

end CompatiblePairsIso

end G
end PadicSections
