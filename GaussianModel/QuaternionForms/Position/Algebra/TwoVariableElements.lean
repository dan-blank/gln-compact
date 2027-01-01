import GaussianModel.QuaternionForms.Position.Algebra.LinearGradients
import GaussianModel.QuaternionForms.Position.Algebra.RelativePosition

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Walls Quaternion
open scoped ENNReal

variable {F D B B' R R' ι : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R] [NRing R'] [NRing B] [NRing B']
  [HasConst B] [HasConst B'] {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {c : Const F →ᵣ B} {c' : Const F →ᵣ B'} {S : Scaling F D} (Δ : Disc S) (Z : Shape D)
  (V : Vars c d (Unit ⊕ Unit)) (y : Pt B) [y.IsAnchored] (χ : ℝ → ℝ) (g : Pt R → ℝ)

def cutoffOfLevel (x : Point d) : Pt R → ℝ := {p | Good p x}.indicator fun p => χ (lev p x)

def probe (p : (Δ.variety V).space y) : ℝ := cutoffOfLevel χ (V.var (.inl ())) p * (cutoffOfLevel χ (V.var (.inr ())) p * g p)

def dipole (q : ℍ) (p : (Δ.variety V).space y) : ℝ := Real.exp (lev p.1 (V.var (.inr ()))) * (rel Δ Z p.1 (V.var (.inl ())) (V.var (.inr ())) * q).re

variable {Δ Z V y χ g} {x : Point d}

variable {Γ : Ground Δ} {m : Γ.ι → Point c}

structure Ground.Chart (Γ : Ground Δ) (Z : Shape D) (ray : Γ.Cone → S3) : Prop where
  places {R ι : Type} [NRing R] [HasConst R] {d : Const F →ᵣ R} {p : Pt R} {m : Γ.ι → Point d} {x : ι → Point d} {a : ι → Γ.Cone} : (∀ i, Γ.Lands p m (x i) (a i)) →
    Δ.PlacesAt Z x p fun i => place (level (a i)) (ray (a i))

end QuaternionForms.Position
