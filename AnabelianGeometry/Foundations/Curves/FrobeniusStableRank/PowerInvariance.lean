import Mathlib
import AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.Statements
import AnabelianGeometry.Foundations.Curves.DualCohomology.Dimension
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.CompositionSymmetry

namespace PadicSections
namespace G

open PadicSections.B
open Classical

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem riemannRochAddLocalSubmodule_le_comap₂ {τ : k →+* k} (φ : L →ₛₗ[τ] L) (C : Set (HPlace k L)) (G G' : HDiv k L)
    (hoff : ∀ f, GrdInOff C G f → GrdInOff C G' (φ f))
    (hon : ∀ f, GrdInOn C G f → GrdInOn C G' (φ f)) :
    riemannRochAddLocalSubmodule k C G ≤ Submodule.comap φ (riemannRochAddLocalSubmodule k C G') := by
  unfold riemannRochAddLocalSubmodule
  apply sup_le
  · rw [Submodule.span_le]; intro f hf
    exact Submodule.mem_sup_left (Submodule.subset_span (hoff f hf))
  · rw [Submodule.span_le]; intro f hf
    exact Submodule.mem_sup_right (Submodule.subset_span (hon f hf))

example (p n : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (c : k) : iterateFrobeniusEquiv k p n c = iterateFrobenius k p n c := by simp
example (p : ℕ) [Fact p.Prime] [CharP k p] : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p


end G
end PadicSections
