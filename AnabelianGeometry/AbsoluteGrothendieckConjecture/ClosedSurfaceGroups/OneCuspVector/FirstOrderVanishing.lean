import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.TorsionPointValues
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.GramBilinearForm

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem hol_C_const (D : PB p h) (c : D.K) : Hol D.β (PowerSeries.C c) := fun _ _ =>
  ⟨{0}, fun _ => PowerSeries.C c, by simp [D.lp_β0.1, expSeries_zero₅], fun _ _ => W72.conv_C c⟩

theorem hol_add_series (D : PB p h) {f g : PowerSeries D.K} (hf : Hol D.β f) (hg : Hol D.β g) : Hol D.β (f + g) :=
  fun r hr => ((D.hFun D.K D.io h D.β D.io_norm D.β_lin).1 r hr _ _ (hf r hr) (hg r hr)).1

theorem hol_mul_series (D : PB p h) {f g : PowerSeries D.K} (hf : Hol D.β f) (hg : Hol D.β g) : Hol D.β (f * g) :=
  fun r hr => ((D.hFun D.K D.io h D.β D.io_norm D.β_lin).1 r hr _ _ (hf r hr) (hg r hr)).2.1

theorem neg_eq_C_mul_and_hol_neg (D : PB p h) {f : PowerSeries D.K} (hf : Hol D.β f) : -f = PowerSeries.C (-1 : D.K) * f ∧
    Hol D.β (-f) := by
  have e : -f = PowerSeries.C (-1 : D.K) * f := by simp
  exact ⟨e, e ▸ hol_mul_series D (hol_C_const D _) hf⟩

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
