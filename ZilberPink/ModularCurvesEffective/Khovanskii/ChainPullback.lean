import Mathlib
import ZilberPink.ModularCurvesEffective.Khovanskii.ArcsThroughPoints

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K.ChainPolynomialPullback

open Metric Set Module Filter Topology KhovanskiiArcs

theorem pol_pull {X Y : Type} {C : KhovanskiiChain X} {D : KhovanskiiChain Y} (φ : Y → X) (hU : MapsTo φ D.U C.U)
    (hG : ∀ g ∈ C.G, (fun y => g (φ y)) ∈ D.G) {d : ℕ} {f : X → ℝ} (h : Pol C d f) :
    Pol D d (fun y => f (φ y)) := by
  induction h with
  | const c => exact .const c
  | gen hg => exact .gen (hG _ hg)
  | add _ _ h1 h2 => exact .add h1 h2
  | mul _ _ h1 h2 => exact .mul h1 h2
  | mono hle _ h1 => exact .mono hle h1
  | congr he _ h1 => exact .congr (fun x hx => he _ (hU hx)) h1

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem smooth_prod {C : KhovanskiiChain X} {D : KhovanskiiChain Y} (hC : Smooth C) (hD : Smooth D) : Smooth (C.prod D) := by
  refine ⟨hC.1.prod hD.1, ?_⟩
  rintro h (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact (hC.2 g hg).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact (hD.2 g hg).comp contDiff_snd.contDiffOn fun p hp => hp.2

theorem smooth_ext {C : KhovanskiiChain X} (hC : Smooth C) : Smooth (C.ext Y) := by
  refine ⟨hC.1.prod isOpen_univ, ?_⟩
  rintro h (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
  · exact (hC.2 g hg).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact (l.contDiff.comp contDiff_snd).contDiffOn

theorem smooth_loc {C : KhovanskiiChain X} (hC : Smooth C) {g : X → ℝ} (hg : ContDiffOn ℝ 1 g C.U) :
    Smooth (C.loc g) := by
  refine ⟨hg.continuousOn.isOpen_inter_preimage hC.1 (isOpen_compl_singleton (x := (0 : ℝ))), ?_⟩
  rintro h (rfl | hh)
  · exact (hg.mono fun x hx => hx.1).inv fun x hx => hx.2
  · exact (hC.2 h hh).mono fun x hx => hx.1

theorem isFirstIntegral_mono {C : KhovanskiiChain X} {α α' K : ℕ} {ξ : X → X →L[ℝ] X} {c : X → ℂ} (h : IsFirstIntegral C α ξ K c)
    (hα : α ≤ α') : IsFirstIntegral C α' ξ K c := by
  obtain ⟨μ, A, k, g, h1, h2, h3, h4, h5, h6⟩ := h.ex
  exact ⟨h.diff, μ, A, k, g, h1.trans hα, h2, h3, fun e => polV_mono (h4 e) hα,
    fun i => ⟨.mono hα (h5 i).1, (h5 i).2⟩, h6⟩

end ModularCurvesEffective.K.ChainPolynomialPullback
