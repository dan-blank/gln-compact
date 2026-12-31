import Mathlib
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Subfield

namespace PadicSections
namespace G
namespace MarkedLineValuations

open B HR AffineCurveCorrespondences PuncturedLineSections Sa Classical

noncomputable section

theorem apply_algebraMap_eq_on_adjoin_simple {K : Type} [Field K] (p : ℕ) (X : Cv K) (s : HE.Cl K)
    (σ : HE.Cl K ≃ₐ[AdjoinOverConstants p X ∅] HE.Cl K) (hs : σ s = s)
    (x : IntermediateField.adjoin (AdjoinOverConstants p X ∅) ({s} : Set (HE.Cl K))) :
    σ (algebraMap _ (HE.Cl K) x) = algebraMap _ (HE.Cl K) x := by
  let S : IntermediateField (AdjoinOverConstants p X ∅) (HE.Cl K) :=
    ((σ : HE.Cl K →+* HE.Cl K).eqLocusField (RingHom.id _)).toIntermediateField
      (fun c => σ.commutes c)
  have hle : IntermediateField.adjoin (AdjoinOverConstants p X ∅) ({s} : Set (HE.Cl K)) ≤ S :=
    IntermediateField.adjoin_simple_le_iff.2 (show σ s = RingHom.id _ s from hs)
  exact hle x.2

theorem isFunField_constantExtension {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
    (hpl : p ≠ l) {ka : Type} [Field ka] [Finite ka] [Algebra ka K] (hK : IsFunField ka K)
    (X : Cv K) (hfin : FiniteDimensional K X.F) : IsFunField (kF (K := K) p) (AdjoinOverConstants p X ∅) :=
  ((hq1_holds p l hpl ka K hK X hfin).2 (AdjoinOverConstants p X ∅) le_rfl
    (by rw [IntermediateField.relfinrank_self]; exact one_ne_zero)).1
