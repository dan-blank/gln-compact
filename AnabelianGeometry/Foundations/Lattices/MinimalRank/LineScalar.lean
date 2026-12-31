import Mathlib
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.EndomorphismFamilies
import AnabelianGeometry.Foundations.LocalFields.WittRing.Statement
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Defs
import AnabelianGeometry.Foundations.Valuations.NewtonBounds.Defs
import AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RepeatedWords
import AnabelianGeometry.Foundations.Families.IdempotentTower.BasisInduction

noncomputable section

namespace PadicSections
namespace G
namespace LineScalar

open TruncatedWittModel KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

section sc

variable (Mv : Model W0 (p : W0) (SiV X)) (ev0 : ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ)
  (bv : ∀ κ, Module.Basis (Fin 1) (PowerQuotientRing W0 (p : W0) κ) (LinearMap.range (ev0 κ)))

def sc (h : ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ) (κ : ℕ) : PowerQuotientRing W0 (p : W0) κ :=
  (bv κ).repr ⟨ev0 κ (h κ (bv κ 0)), LinearMap.mem_range_self _ _⟩ 0

end sc

end LineScalar
end G
end PadicSections
