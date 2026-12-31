import AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open IntermediateField Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.ResiduesAndForms.C.Res
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q) (T : BranchedGaloisCover k Q) (x : k) (u : T.KK) (P : Fin 4 → Place k T.KK)
def IsTowerOverFourPuncturedLine : Prop := x ≠ 0 ∧ x ≠ 1 ∧ Transcendental k u ∧ k⟮u⟯ = fx k T.af ⊤ ∧ MarkedSurfaceGroups.IsRamifiedOnlyAtMarks T (fun i => S.c i (ofAdd 1)) P ∧ ∀ i, (P i).1.valuation (cu u (algebraMap k _ x) i) < 1
end
end ProPGrothendieck.FourPuncturedLine.G
