import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Evaluation

namespace AbsoluteGrothendieck.LeafBundles.LeafBundleExample

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def powerSeriesCoeffAction (S : W4Base p Cp G) (σ : G) : MvPowerSeries (Fin S.g) Cp →+* MvPowerSeries (Fin S.g) Cp :=
  MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ)

theorem powerSeriesCoeffAction_coeff (S : W4Base p Cp G) (σ : G) (f : MvPowerSeries (Fin S.g) Cp)
    (I : Fin S.g →₀ ℕ) : coeff I (powerSeriesCoeffAction S σ f) = σ • coeff I f := by
  simp [powerSeriesCoeffAction, coeff_map]

theorem powerSeriesCoeffAction_int (S : W4Base p Cp G) (σ : G) (f : MvPowerSeries (Fin S.g) Cp)
    (hf : f ∈ S.integralPowerSeries) : powerSeriesCoeffAction S σ f ∈ S.integralPowerSeries := by
  intro I
  rw [powerSeriesCoeffAction_coeff, S.isom]
  exact hf I

theorem powerSeriesCoeffAction_mul (S : W4Base p Cp G) (σ τ : G) (f : MvPowerSeries (Fin S.g) Cp) :
    powerSeriesCoeffAction S (σ * τ) f = powerSeriesCoeffAction S σ (powerSeriesCoeffAction S τ f) := by
  ext I
  simp [powerSeriesCoeffAction_coeff, mul_smul]

theorem powerSeriesCoeffAction_one (S : W4Base p Cp G) (f : MvPowerSeries (Fin S.g) Cp) :
    powerSeriesCoeffAction S 1 f = f := by
  ext I
  simp [powerSeriesCoeffAction_coeff]

end

end AbsoluteGrothendieck.LeafBundles.LeafBundleExample
