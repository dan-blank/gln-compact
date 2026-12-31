import Mathlib
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace HzMdG

open TruncatedWittModel

structure Geo (W : Type) [CommRing W] (p : W) (ι : Type) [Fintype ι] (q : ℕ) [NeZero q] where
  A : ℕ → Type
  [cr : ∀ κ, CommRing (A κ)]
  [alg : ∀ κ, Algebra (PowerQuotientRing W p κ) (A κ)]
  D : ∀ κ, PsiSemilinearData.Dat (A κ) q
  H : ∀ κ, ι → A κ
  red : ∀ κ, A (κ + 1) →+* A κ
  T : (ι → Fin q) → ∀ κ, Module.End (PowerQuotientRing W p κ) (A κ)
  Ps : ∀ κ, A (κ + 1) →+ A κ
  F : ∀ κ, ℕ → Submodule (PowerQuotientRing W p κ) (A κ)
  N : ℕ → ℕ

attribute [instance] Geo.cr Geo.alg

variable {W : Type} [CommRing W] {p : W} {ι : Type} [Fintype ι] {q : ℕ} [NeZero q]

end HzMdG
end G
end PadicSections
