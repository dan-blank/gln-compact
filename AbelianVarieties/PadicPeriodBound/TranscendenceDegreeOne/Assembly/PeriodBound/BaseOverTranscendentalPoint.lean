import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Assembly.LegendreFamily.LevelThree

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
section
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
theorem lemmaOne_eight [Fact l.Prime] (s : Bse c p) (χ : s.Cut) {ϱ : ℕ} (T : Trn s.π s.lam ϱ) :
    s.Kf ∧ χ.Nea χ.Λ ∧ T.Spt χ ∧ T.Low χ ∧ T.ChangesOneShortColumn χ ∧ (T.One χ.Λ → T.Eq χ) := by
  have kf := hull_points_on_cover_holds _ _ _ _ _ _ _ _ _ _ c p s
  have nea := change_of_centres _ _ _ _ _ _ _ _ _ _ c p s χ (nearness_holds periodBound_input_holds.sec.2.2.2 _ _ _ _ _ _ _ _ _ _ c p s kf (two_sources_holds _ _ _ _ _ _ _ _ _ _ c p s) χ)
  have spt := turnedReadingsStatement_holds _ _ _ _ _ _ _ _ _ _ c p s ϱ T χ kf
  exact ⟨kf, nea, spt, turned_reading_lower_bound _ _ _ _ _ _ _ _ _ _ c p s ϱ T χ kf spt, turned_reading_moves _ _ _ _ _ _ _ _ _ _ c p s ϱ T χ kf spt nea, mean_isometric_relation _ _ _ _ _ _ _ _ _ _ c p s ϱ T χ kf spt⟩
end
end TranscendenceDegreeOne.E
