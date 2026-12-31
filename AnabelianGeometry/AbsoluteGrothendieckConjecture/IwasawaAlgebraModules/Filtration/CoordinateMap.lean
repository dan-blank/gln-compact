import AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.LeibnizRule.EquivariantMap
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Derivation.SpanUniqueness
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates
namespace AbsoluteGrothendieck.IwasawaAlgebraModules.FIL
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {h R m : ℕ} (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p]))

def coordinatesLinearMap (R : ℕ) : (Fin R → padicIntMvPowerSeries p h) →ₗ[ℤ_[p]] (Fin R × Fin m → ℤ_[p]) where
  toFun := pc p π
  map_add' x y := by funext q; simp [pc]
  map_smul' c x := by funext q; simp [pc]

theorem coordinatesLinearMap_apply (x : Fin R → padicIntMvPowerSeries p h) : coordinatesLinearMap p π R x = pc p π x := rfl

theorem fil_surj (hs : Function.Surjective π) (y : Fin R × Fin m → ℤ_[p]) : ∃ x, pc p π x = y := by
  choose s hs using hs
  exact ⟨fun r => s fun a => y (r, a), by funext q; simp only [pc, hs]⟩

theorem fil_ker {n j : ℕ} (hπ : Coord p h n j π) {f : padicIntMvPowerSeries p h} (hf : π f = 0) (l : padicIntMvPowerSeries p h) :
    π (l * f) = 0 := by
  obtain ⟨e, he⟩ := (hπ.2.1 f).1 hf
  exact (hπ.2.1 _).2 ⟨e, by rw [← mul_smul_comm]; exact Ideal.mul_mem_left _ _ he⟩

theorem fil_zero {n j : ℕ} (hπ : Coord p h n j π) {f : padicIntMvPowerSeries p h} (hf : f ∈ OmegaIdeal p h n ^ j) :
    π f = 0 := (hπ.2.1 _).2 ⟨0, by simpa using hf⟩

theorem padicComplexCoordinates_add (x y : Fin R → padicIntMvPowerSeries p h) : complexPadicCoordinates p π (x + y) = complexPadicCoordinates p π x + complexPadicCoordinates p π y := by
  funext q; simp [complexPadicCoordinates, pc]

theorem padicComplexCoordinates_sub (x y : Fin R → padicIntMvPowerSeries p h) : complexPadicCoordinates p π (x - y) = complexPadicCoordinates p π x - complexPadicCoordinates p π y := by
  funext q; simp [complexPadicCoordinates, pc]

theorem padicComplexCoordinates_zero : complexPadicCoordinates p π (0 : Fin R → padicIntMvPowerSeries p h) = 0 := by
  funext q; simp [complexPadicCoordinates, pc]

theorem padicComplexCoordinates_smul (c : ℤ_[p]) (x : Fin R → padicIntMvPowerSeries p h) :
    complexPadicCoordinates p π (c • x) = padicIntToComplexPadic p c • complexPadicCoordinates p π x := by
  funext q; simp [complexPadicCoordinates, pc]

theorem padicComplexCoordinates_sum {ι : Type} (s : Finset ι) (x : ι → Fin R → padicIntMvPowerSeries p h) :
    complexPadicCoordinates p π (∑ i ∈ s, x i) = ∑ i ∈ s, complexPadicCoordinates p π (x i) := by
  funext q; simp [complexPadicCoordinates, pc, Finset.sum_apply]

theorem fil_top (hs : Function.Surjective π) (n : ℕ) : GG p n R π 0 = ⊤ := by
  classical
  rw [eq_top_iff, ← (Pi.basisFun ℂ_[p] (Fin R × Fin m)).span_eq, Submodule.span_le]
  rintro _ ⟨q, rfl⟩
  obtain ⟨x, hx⟩ := fil_surj p π hs (Pi.single q 1)
  refine Submodule.subset_span ⟨x, fun r => by simp, ?_⟩
  funext q'
  simp only [complexPadicCoordinates, hx, Pi.basisFun_apply, Pi.single_apply]
  split_ifs <;> simp

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.FIL
