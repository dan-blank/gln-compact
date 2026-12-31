import Mathlib
import AlgebraicGeometry.Resolution.Blowup.StrictTransform
import AlgebraicGeometry.Resolution.Blowup.Transforms
import AlgebraicGeometry.Resolution.Descent.SeqCalculus
import AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ConcatTailEquiv
import AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import AlgebraicGeometry.Resolution.Principalization.OrderReduction.StrictPullbackDatum
import AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem strictTransform_unitIdeal {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    strictTransform f Z ⊤ = ⊤ := by
  have h := totalTransform_le_strictTransform f Z (⊤ : X.IdealSheafData)
  have h2 : (⊤ : X'.IdealSheafData) ≤ strictTransform f Z ⊤ := by
    refine le_trans ?_ h
    simp
  exact top_le_iff.mp h2

theorem BlowupData.transport_top {X : Scheme.{u}} (d : BlowupData X) (i : ℕ) :
    d.transport i ⊤ = ⊤ := by
  induction i with
  | zero =>
      rw [BlowupData.transport_zero]
      simp
  | succ i ih =>
      rw [BlowupData.transport_succ, ih, strictTransform_unitIdeal]

end Hironaka

end
