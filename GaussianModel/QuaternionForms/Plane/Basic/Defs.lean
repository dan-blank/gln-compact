import GaussianModel.QuaternionForms.Plane.Defs.Holomorphic
import GaussianModel.QuaternionForms.ValuedField.ConvergenceInMeasure.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
variable {E : Type} [VField E] {T : Type*} [MeasurableSpace T] {ι : Type}

namespace Spot

variable (E) in
def of (t : ℝ) : Spot E := ⟨1, t, 0, by simp⟩

def radius (x : Spot E) : ℝ := Real.exp (-x.depth)

open Classical in
def roots (n : ℕ) (y : Spot E) : Finset (Spot E) := if h : {x | x ^ radix E ^ n = y}.Finite then h.toFinset else ∅

end Spot

def conjLabel (w : Eˣ) (u : Label E T) : Label E T where
  toFun V := w * u V * ↑w⁻¹
  law := u.law
  mul a b := by simp [mul_assoc, ← u.mul a b]
  compl a := by simp [u.compl a, mul_sub, sub_mul]
  rank a := by rw [rank_mul_unit (Units.isUnit _), rank_unit_mul w.isUnit, u.rank a]
  junk a := by simp [u.junk a]

structure HasDirectIntegralInMeasure [MetricSpace T] (u : Label E T) (a : T → E) : Prop where
  compact : IsCompact u.law.support
  bounded : ∃ C : ℝ, ∀ V, C ≤ v (u V)
  cont : ContinuousOn (fun y => toMeas (a y)) u.law.support
  apart : ∀ y ∈ u.law.support, a y ⫫ u

variable [HasLimits E]
open HasLimits

variable (E) in
def ultra : Ultrafilter ℕ := (chain (E := E)).ultra

variable (E) in
def stage (L : Stage) : Subring E := ((chain (E := E)).incl L).toRingHom.range

structure GradedLine.In (G : GradedLine E) (L : Stage) : Prop where
  unit (n i j : ℕ) : G.unit n i j ∈ stage E L
  weight (t : ℝ) : G.weight t ∈ stage E L

namespace Plane
variable (P : Plane E)

structure In (L : Stage) : Prop where
  line : P.line.In L
  pos (x : Spot E) (V : Set ℂ) : P.pos x V ∈ stage E L

end Plane

end QuaternionForms
