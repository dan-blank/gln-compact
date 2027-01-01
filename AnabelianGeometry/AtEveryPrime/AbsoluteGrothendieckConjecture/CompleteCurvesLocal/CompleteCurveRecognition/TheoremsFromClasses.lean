import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CompleteCurveRecognition.TheoremsFromClasses
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.GaloisElements

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb NoStableNoncuspidalProcyclic HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F} {g : ℕ}
    {a b : Fin g → (⊤ : Subgroup F)}

def as_base_atEveryPrime (h1 : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) (h2 : SurfSys p ⊤ g a b) (h3 : CurveSurfaceGroup.Act p ρ1 ρ) (h4 : H2G p ρ1 a b)
    (h5 : OnlyWeightsZeroOne p ρ) : BaseAtEveryPrime p where
  H0 := H0
  F := F
  ρ := ρ
  g := g
  α := a
  β := b
  hyp := ⟨h1, h2, fun σ l l' hl hl' => by
    rw [← h3.2.2.2 σ ⟨_, (h3.2.2.1 σ).1 σ.2⟩ rfl]
    exact h4 _ l l' hl hl'⟩
  w01 := h5

def as_arith_atEveryPrime (h1 : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) (h2 : SurfSys p ⊤ g a b) (h3 : CurveSurfaceGroup.Act p ρ1 ρ) (h4 : H2G p ρ1 a b)
    (h5 : OnlyWeightsZeroOne p ρ) : ArithAtEveryPrime (as_base_atEveryPrime h1 h2 h3 h4 h5) where
  G1 := G1
  G1_open := h3.1
  ρ1 := ρ1
  cont := h3.2.1
  mem := h3.2.2.1
  res := h3.2.2.2
  marked := h4
  ht := AbsoluteGrothendieck.PuncturedLineInertia.langFixedVectorBasis_holds p G1 H0 F ρ1 ρ h3 (as_fg h1.2.2.1 h2) h1.2.2.2.2.2

end

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition
