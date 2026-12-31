import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DivisorFromOrders

noncomputable section

namespace PadicSections
namespace G

open B

theorem ordAt_eq_of_isDivOf₂ {K F : Type} [Field K] [Field F] [Algebra K F]
    (hex : ∀ V : HPlace K F, ∃ t : F, IsUnif V t) {f : F} {D : HDiv K F}
    (hD : IsDivOf K F f D) (V : HPlace K F) : PadicSections.K.HyperellipticPrincipalDivisors.ordAt f V = D V := by
  obtain ⟨t, ht⟩ := hex V
  exact PadicSections.K.HyperellipticPrincipalDivisors.unif_zpow_inj V ht
    ((PadicSections.K.HyperellipticPrincipalDivisors.ordAt_spec ht (hD V t ht) t ht).symm.trans (hD V t ht))

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

end G
end PadicSections

end
