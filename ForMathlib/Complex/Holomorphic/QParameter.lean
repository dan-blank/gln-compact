import ForMathlib.Compatibility02.Lemmas

open Complex Filter Metric Set Topology
open scoped Real

namespace Complex

instance instNeBotComapRealImAtTop : (comap im atTop).NeBot := atTop_neBot.comap_of_surj im_surjective

end Complex

namespace Complex

open Function.Periodic

variable {X : Type*} [TopologicalSpace X] {f y : ℂ → X}

variable (f y) in
structure ExtendsOverPuncture : Prop where
  continuousOn : ContinuousOn f (ball 0 1)
  apply_qParam : ∀ u, 0 < u.im → f (qParam 1 u) = y u

theorem ExtendsOverPuncture.comp (h : ExtendsOverPuncture f y) {X' : Type*} [TopologicalSpace X']
    {g : X → X'} (hg : Continuous g) : ExtendsOverPuncture (g ∘ f) (g ∘ y) :=
  ⟨hg.comp_continuousOn h.continuousOn, fun u hu ↦ congrArg g (h.apply_qParam u hu)⟩

end Complex
