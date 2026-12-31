import Mathlib
import AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import AlgebraicGeometry.Resolution.Blowup.Sequence
import AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import AlgebraicGeometry.Resolution.Derivations.OrderComap
import AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MarkedBlowupSeq

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem structMap_zero (s : MarkedBlowupSeq p I m E) :
    s.toBlowupSeq.structMap 0 = s.toBlowupSeq.isoZero.hom := by
  have h0 : s.toBlowupSeq.down (le_refl 0) = 𝟙 (s.toBlowupSeq.obj 0) := by
    rw [BlowupSeq.down_def]
    have hid : (CategoryTheory.homOfLE (le_refl (0 : ℕ))).op = 𝟙 (Opposite.op (0 : ℕ)) := rfl
    rw [hid, CategoryTheory.Functor.map_id]
  rw [BlowupSeq.structMap_def, h0, Category.id_comp]

theorem structMap_succ_apply (s : MarkedBlowupSeq p I m E) (i : ℕ)
    (x : ↥(s.toBlowupSeq.obj (i + 1))) :
    (s.toBlowupSeq.structMap (i + 1)).base x =
      (s.toBlowupSeq.structMap i).base ((s.toBlowupSeq.blowupMap i).base x) := by
  have h : s.toBlowupSeq.blowupMap i ≫ s.toBlowupSeq.structMap i =
      s.toBlowupSeq.structMap (i + 1) := by
    rw [s.toBlowupSeq.blowupMap_eq_down i]
    exact s.toBlowupSeq.structMap_down (Nat.le_succ i)
  rw [← h]
  rfl

theorem comap_ideal_le_ideal_succ (s : MarkedBlowupSeq p I m E) (i : ℕ)
    (hi : i < s.toBlowupSeq.length) :
    (s.ideal i).comap (s.toBlowupSeq.blowupMap i) ≤ s.ideal (i + 1) := by
  rw [← s.ideal_succ i hi]
  exact fun U => Ideal.mul_le_right

theorem support_ideal_succ_subset (s : MarkedBlowupSeq p I m E) (i : ℕ)
    (hi : i < s.toBlowupSeq.length) :
    (((s.ideal (i + 1)).support : Set ↥(s.toBlowupSeq.obj (i + 1)))) ⊆
      ⇑(s.toBlowupSeq.blowupMap i).base ⁻¹'
        (((s.ideal i).support : Set ↥(s.toBlowupSeq.obj i))) := by
  refine subset_trans (SetLike.coe_subset_coe.mpr
    (Scheme.IdealSheafData.support_antitone (s.comap_ideal_le_ideal_succ i hi))) ?_
  exact (Scheme.IdealSheafData.support_comap _ _).le

end MarkedBlowupSeq

theorem MarkedTriple.Valid.isNoetherian {T : MarkedTriple.{u}} (hV : T.Valid) :
    AlgebraicGeometry.IsNoetherian T.scheme := by
  have : AlgebraicGeometry.LocallyOfFiniteType T.structMap := hV.locallyOfFiniteType
  have : AlgebraicGeometry.QuasiCompact T.structMap := hV.quasiCompact
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) := inferInstance
  exact isNoetherian_of_locallyOfFiniteType T.structMap

end Hironaka
