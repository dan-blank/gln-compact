import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainTheorems.Reduction

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A A₁ A₂ : CurveWithCusps X} {e b : X.Au → ℤ_[p]} {d d₁ d₂ : SheetWithZero 2 X} {a a' : ℂ_[p]} (p2 : p ≠ 2)
include p2
theorem exists_Lz_of_Zo_of_Hz (z : IsSimpleZeroOffCusps A e d) (h : A.IsPadicClass p b) : ∃ φ, IsFormSeriesOnSheet A b d φ := by
  obtain ⟨c, φ, o⟩ := z.2.2.2.2.2 b h
  obtain rfl := (((l1_holds p X p2 A _ _ _ _ o.2.1).2 p X.ζ _ X.ep h).2 c _ o.2).1.2 fun s m r => Hz_apply_eq_zero_of_mem_K h (Subgroup.mem_sInf.2 fun H k => k.2.2 _ o.2.1.2.2.2.1.2.1.1.1 z.2.2.2.1 s m r)
  exact ⟨φ, o⟩
theorem hz_le (l : A.IsCoveringWithSameCusps A₁) (k : A₁.IsCoveringWithSameCusps A₂) : A.IsCoveringWithSameCusps A₂ := ⟨((((levelsRanksParameters_holds p X p2 A).2.1 A₁ l).2.2.2.2 _).1 k.1).1, k.2.trans l.2⟩
end ProPGrothendieck.CurvesOverTowers
