import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part26
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part25
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.GaloisIsometry

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField ProPGrothendieck.CurveTowers.S ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.CurveTowers.U.W
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.U.M Multiplicative
open ProPGrothendieck.CurveTowers.T.B (Lw InertialCentralizer)
open ProPGrothendieck.CurveTowers.A.P (cu)
theorem valuation_comap_lt_one_iff₇ {F : Type} [Field F] (σ : F ≃+* F) (V : ValuationSubring F) (z : F) : (V.comap σ.toRingHom).valuation z < 1 ↔ V.valuation (σ z) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₈, valuation_lt_one_iff_eq_zero_or_inv_notMem₈, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]; rfl
variable {p : ℕ} [hp : Fact p.Prime] {Y : A.P.Su p} {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q}
end ProPGrothendieck.CurveTowers.U
