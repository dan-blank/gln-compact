import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.InvertibleBundles.Defs
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Volumes.Translates

namespace SteinbergRankThree.Surface.Var

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Power Filter Topology TopologicalSpace

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {K : Set G} {ξ ξ' : v.variety.Cl} {c ε η : ℝ}

noncomputable def jointVolume (ξ ξ' : v.variety.Cl) (g : G) : ℝ := (ξ + v.shiftCl g ξ') ⬝ (ξ + v.shiftCl g ξ')

theorem jointVolume_eq (ξ ξ' : v.variety.Cl) (g : G) : jointVolume ξ ξ' g = ξ ⬝ ξ + ξ' ⬝ ξ' + 2 * (ξ ⬝ v.shiftCl g ξ') := by
  simp only [jointVolume, add_dot, dot_add, dot_shiftCl, dot_comm _ ξ]; ring

theorem eventually_le_jointVolume (x : Nef ξ) (x' : Nef ξ') {g : G} (lt : c < jointVolume ξ ξ' g) : ∀ᶠ h in 𝓝 g, c ≤ jointVolume ξ ξ' h := by
  filter_upwards [((continuous_const_mul g⁻¹).tendsto' g 1 (by simp)).eventually
    (eventually_le_dot_shiftCl (ζ := v.shiftCl g ξ') x (Hom.nef _ x') _ (half_pos (sub_pos.2 lt)))] with h l
  have : (v.shiftCl (g⁻¹ * h)).comp (v.shiftCl g) = v.shiftCl h := ext_cls fun X f => by
    simp [← cls_shifted f, ← cls_shifted (finite_shifted f g), shifted_shifted (v := v) f.over]
  rw [← ContinuousLinearMap.comp_apply, this] at l
  rw [jointVolume_eq] at l ⊢; linarith

end SteinbergRankThree.Surface.Var
