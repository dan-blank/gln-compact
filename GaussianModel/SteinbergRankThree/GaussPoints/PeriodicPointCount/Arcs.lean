import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.FrobeniusGraphOrders
import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.CentralFrobenius
import GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Orders
import GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.RealExponentField.Field
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Converse.Main
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Homomorphisms
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower
import GaussianModel.Foundations.Laurent.Series.Scalars
import GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.RealExponentField.LeadingTerms
import GaussianModel.SteinbergRankThree.Frames.Classes
import GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Separation.Tubes Hodge Hodge.Variety
open scoped NNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {R : 𝓜.S.Laws} {ε : ℝ}
  {P : Path 𝓜 → Prop} {X N A : 𝓜.Fn.Sub Unit} {𝒳 : Set (𝓜.Fn.Sub Unit)}

variable (R) in
structure Accuracy where
  𝒳 : Set (𝓜.Fn.Sub Unit)
  compact : IsCompact 𝒳
  subset : 𝒳 ⊆ contactElements R
  δ : ℝ
  pos : 0 < δ

namespace Accuracy
variable (𝒜 ℬ : Accuracy R) {f g : 𝓜.Fn.Sub Unit → ℝ}

def Holds (f : 𝓜.Fn.Sub Unit → ℝ) : Prop := ∀ X ∈ 𝒜.𝒳, f X ≤ 𝒜.δ

@[simps] def half : Accuracy R := { 𝒜 with δ := 𝒜.δ / 2, pos := half_pos 𝒜.pos }

def and : Accuracy R := ⟨𝒜.𝒳 ∪ ℬ.𝒳, 𝒜.compact.union ℬ.compact, Set.union_subset 𝒜.subset ℬ.subset, min 𝒜.δ ℬ.δ, lt_min 𝒜.pos ℬ.pos⟩

variable {𝒜 ℬ}

theorem Holds.left (h : (𝒜.and ℬ).Holds f) : 𝒜.Holds f := fun X m => (h X (.inl m)).trans (min_le_left ..)

theorem Holds.right (h : (𝒜.and ℬ).Holds f) : ℬ.Holds f := fun X m => (h X (.inr m)).trans (min_le_right ..)

theorem Holds.add {h : _ → ℝ} (a : 𝒜.half.Holds f) (b : 𝒜.half.Holds g) (l : ∀ X, h X ≤ f X + g X) : 𝒜.Holds h :=
  fun X m => (l X).trans ((add_le_add (a X m) (b X m)).trans_eq (add_halves _))

end Accuracy

variable {x : Place W σ} (𝓢 : Setting 𝓜 x)

theorem const_baseChange_of_const (c : 𝓜.v.const X) : 𝓢.V.const (𝓢.old X) := 𝓢.toMap.const c

theorem excess_reduction_arc (w : 𝓢.B.Arc) (X Y : 𝓢.B.κ.Sub Unit) : exc (red (w.j X)) (red (w.j Y)) = exc X Y := w.centre.j.excess_hom_eq X Y

def path (w : 𝓢.B.Arc) (y : 𝓢.B.Rat) : Path 𝓜 where
  L := w.κ
  x := w.x.comp 𝓢.old.toPoint
  y := (w.j.toPoint.comp y.x).comp 𝓢.old.toPoint
  const c := (congrArg (fun X => w.j X) (y.const (const_baseChange_of_const 𝓢 c))).trans (w.const (const_baseChange_of_const 𝓢 c)).symm
  flat _ _ := ((w.j.excess_hom_eq ..).trans (excess_reduction_arc 𝓢 w ..).symm).le

structure Within (a : Letters 𝓢.F) (c : ℝ) : Prop where
  finite : a.Finite 𝓢.V
  le : a.cls 𝓢.V ≤ c • 𝓢.v.H

def Forward (a : 𝓜.v.variety.Cl) : Prop := 0 ≤ a ⬝ a ∧ 0 ≤ 𝓜.v.H ⬝ a

namespace Within
variable {𝓢} {a b : Letters 𝓢.F} {c d : ℝ}

theorem add (h : Within 𝓢 a c) (k : Within 𝓢 b d) : Within 𝓢 (a + b) (c + d) :=
  ⟨h.1.add k.1, by rw [map_add, add_smul]; exact add_le_add h.2 k.2⟩

theorem smul (h : Within 𝓢 a c) (t : ℝ≥0) : Within 𝓢 (t • a) (t * c) :=
  ⟨h.1.smul t, by rw [map_smul, mul_smul]; exact smul_le_smul_of_nonneg_left (a := (t : ℝ)) h.2 t.2⟩

theorem mono (h : Within 𝓢 a c) (l : c ≤ d) : Within 𝓢 a d := ⟨h.1, h.2.trans (smul_le_smul_of_nonneg_right l 𝓢.v.tower.nef_H.nonneg)⟩

theorem nef (a : Letters 𝓢.F) : Nef (a.cls 𝓢.V) := by
  induction a using Finsupp.induction_linear with
  | zero => simpa using (nef_cls (V := 𝓢.V) 1).smul le_rfl
  | add a b x y => exact map_add (Letters.cls 𝓢.V) a b ▸ x.add y
  | single X t => rw [Letters.cls, Finsupp.linearCombination_single]; exact (nef_cls X).smul t.2

theorem degree (h : Within 𝓢 a c) : 𝓢.v.H ⬝ a.cls 𝓢.V ∈ Set.Icc 0 c :=
  ⟨𝓢.v.tower.nef_H.dot_nonneg (nef a), by simpa using 𝓢.v.tower.nef_H.dot_le h.2⟩

end Within

end SteinbergRankThree.Gauss.Count
