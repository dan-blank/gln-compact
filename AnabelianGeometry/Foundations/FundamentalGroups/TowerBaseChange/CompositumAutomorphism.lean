import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.TwistedTensorMap

noncomputable section

namespace PadicSections.G
namespace GenBCStepAutB

open scoped TensorProduct
open GenBCStepAutA

theorem linInd_all {ka A' Lb L' : Type} [Field ka] [Field A'] [Field Lb] [Field L'] [Algebra ka Lb]
    [Algebra A' L'] (jL : Lb →+* L')
    (hli : ∀ (m : ℕ) (v : Fin m → Lb), LinearIndependent ka v →
      LinearIndependent A' (fun i => jL (v i)))
    {ι : Type} (v : ι → Lb) (hv : LinearIndependent ka v) :
    LinearIndependent A' (fun i => jL (v i)) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  have h0 : LinearIndependent ka (fun k : Fin s.card => v (s.equivFin.symm k)) :=
    (hv.comp (Subtype.val : s → ι) Subtype.val_injective).comp _ s.equivFin.symm.injective
  have h1 := (hli s.card _ h0).comp s.equivFin s.equivFin.injective
  convert h1 using 1
  funext i
  simp

end GenBCStepAutB
end PadicSections.G
