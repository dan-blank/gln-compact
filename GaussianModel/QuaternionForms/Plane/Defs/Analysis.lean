import GaussianModel.QuaternionForms.Plane.Defs.FieldWithLimits
import GaussianModel.QuaternionForms.ValuedField.Defs
import GaussianModel.Foundations.Laurent.OperatorsAndLabels.LabelProducts

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal
variable {E : Type} [VField E]

def Tail (C κ : ℝ) (a : E) : Prop := ∀ s, 0 ≤ s → rks (-s) a ≤ C * Real.exp (-κ * s)

def Moderate (A : Set E) : Prop := ∃ C κ, 0 < C ∧ 0 < κ ∧ ∀ a ∈ A, Tail C κ a

section
variable {X : Type*} [TopologicalSpace X]

structure IsFun (U : Set X) (a : X → E) : Prop where
  cont : ∀ y ∈ U, TendstoM a (𝓝[U] y) (a y)
  moderate : ∀ K ⊆ U, IsCompact K → Moderate (a '' K)

def LocBounded (U : Set X) (a : X → E) : Prop := ∀ K ⊆ U, IsCompact K → ∃ C : ℝ, ∀ y ∈ K, C ≤ v (a y)

end

section
variable {T ι : Type*} [MeasurableSpace T]

structure HasVal (e : Set T → E) (h : T → ℝ) (a : E) : Prop where
  unit : IsUnit a
  commute (V : Set T) : Commute (e V) a
  le {V : Set T} {c : ℝ} : (∀ y ∈ V, c ≤ h y) → c ≤ v (e V * a)
  inv {V : Set T} {c : ℝ} : (∀ y ∈ V, h y ≤ c) → (-c : ℝ) ≤ v (e V * Ring.inverse a)

def riemannSum (u : Label E T) (a : T → E) (f : SimpleFunc T T) : E := ∑ y ∈ f.range, u (f ⁻¹' {y}) * a y

variable [MetricSpace T]

def finePartitions (K : Set T) : Filter (SimpleFunc T T) := ⨅ δ > 0, 𝓟 {f | ∀ y ∈ K, f y ∈ K ∧ dist (f y) y < δ}

def directIntegralInMeasure (u : Label E T) (a : T → E) : E := Classical.epsilon (TendstoM (riemannSum u a) (finePartitions u.law.support))

end

def laurentMonomial₂ (n : ℤ) (x : Spot E) : Spot E := x ^ n

def HasVSum {κ : Type*} (f : κ → E) (a : E) : Prop := ∀ s : ℝ, ∀ᶠ S : Finset κ in atTop, s ≤ v (a - ∑ n ∈ S, f n)

variable [HasScalars E] {κ X : Type*} (m : κ → X → Spot E) (D : Set X)

structure Expands (c : κ → E) (a : X → E) : Prop where
  bounded (n : κ) : ⊥ < v (c n)
  sum : ∀ x ∈ D, HasVSum (fun n => (m n x).val • c n) (a x)

def IsSeries (a : X → E) : Prop := ∃ c, Expands m D c a

abbrev IsAnalytic (I : Set ℝ) (a : Spot E → E) : Prop := IsSeries laurentMonomial₂ {x | x.depth ∈ I} a

end QuaternionForms
