import GaussianModel.Foundations.Laurent.GaloisGroup.Basic

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function MeasureTheory Label
variable {R R' : Type} [OpField R] [OpField R'] {G H K : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] [Group K] [TopologicalSpace K] [MeasurableSpace K] [CGroup K]
  {T : Type*} [MeasurableSpace T] {Y Y' : Cover R G} {Z : Cover R H} {φ : R →ₒ R'} {a b : Frame} {u u' : Frame →[Sym] Label R G} {m : Link R G}
set_option linter.unusedSectionVars false

namespace Cover

@[simp] theorem isHaar_image : (Y.image φ).IsHaar ↔ Y.IsHaar := .rfl

theorem law_prod (ab : a ⫫ b) : (Y.prod Z a b).law = (Y a.fst b.fst).law.prod (Z a.snd b.snd).law := by
  rw [toLink_prod, Link.prod_apply ab, law_pair (by apart)]

namespace IsHaar
variable (h : Y.IsHaar)
include h

theorem image (φ : R →ₒ R') : (Y.image φ).IsHaar := h
theorem prod (k : Z.IsHaar) : (Y.prod Z).IsHaar := fun _ _ ab => by rw [law_prod ab, h (by apart), k (by apart), prod_haarLaw]
theorem push {π : G →ₜ* H} (s : Surjective π) : (Y.push π).IsHaar := fun _ _ ab => by simp [h ab, map_haarLaw π s]

theorem prod_push (Z : Cover R H) {π : G × H →ₜ* K} (s : Surjective fun g => π (g, 1)) : ((Y.prod Z).push π).IsHaar := fun _ _ ab => by
  rw [toLink_push, Link.push_apply, law_map, law_prod ab, h (by apart)]
  refine map_prod_of_slices π.continuous.measurable fun y => ?_
  rw [← map_mul_right_eq_self (haarLaw K) (π (1, y)), ← map_haarLaw (π.comp (.inl G H)) s, Measure.map_map (by fun_prop) (map_continuous _).measurable]
  congr; ext; simp [← map_mul]

variable [MulAction G T] [MeasurableSMul₂ G T] [StandardBorelSpace T] [MulAction.IsPretransitive G T] {s : Frame →[Sym] Label R T}

end IsHaar
end Cover
end GaussianFoundations.Laurent
