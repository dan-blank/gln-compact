import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {G X : Type} [Group G] [TopologicalSpace G] [Pf G] [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]

def w0_red (s : X → ℤ_[p]) (hs : Continuous s) (j : ℕ) : LocallyConstant X (ZMod (p ^ j)) :=
  ⟨fun t => PadicInt.toZModPow j (s t), (isLocallyConstant_toZModPow₉ j).comp_continuous hs⟩

omit [CompactSpace X] in
theorem w0_int (μ : TestFunctionFunctional p X) (hμ : IsPadicMeasure₂ μ) (s : X → ℤ_[p]) (hs : Continuous s) :
    ∃ y : ℤ_[p], ∀ j, PadicInt.toZModPow j y = μ j (w0_red s hs j) :=
  exists_padicInt_of_compatible_residues₂ _ fun k _ hk => (hμ.2 _ _ (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k))).toAddMonoidHom _ _
    fun t => (PadicInt.cast_toZModPow _ _ hk (s t)).symm).symm

end ProPGrothendieck.CuspidalExtension
