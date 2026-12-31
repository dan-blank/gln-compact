import GaussianModel.AllRanks.Laplacian.Main
import GaussianModel.AllRanks.Ball.Main
import GaussianModel.AllRanks.Chain.Green
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
variable {E : Type} [VField E] {n : ℕ} [NeZero n]

abbrev V (n : ℕ) := Fin n → 𝔸

def TranslateVolumeLe (B : Set (V n)) (M : ℝ) (S : Set (V n)) : Prop := ∀ w, volume {a ∈ B | w + a ∈ S} ≤ .ofReal M

structure Far (B : Set (V n)) (δ : ℝ) (ν : Measure (V n)) : Prop where
  prob : IsProbabilityMeasure ν
  le {S} : MeasurableSet S → ∀ u ∈ B, ν.real S ≤ ν.real ((· + u) ⁻¹' S) + δ

def Similar (α₀ α : Profile (FarGroup n)) : Prop := ∃ g : V n ≃ₜ+ V n, ∀ u, α (shift u) = α₀ (shift (g u))

structure IsLattice (N : (lin E).Sub Unit) (Λ : E) : Prop where
  int : 0 ≤ v Λ
  le : ran Λ ≤ N

def length (η : ℝ) (X : (lin E).Sub Unit) (Λ : E) : ℝ := lenQuot η X Λ / η

def Inside (η ε : ℝ) (X Y : (lin E).Sub Unit) : Prop := ∀ Λ, IsLattice X Λ → length η Y Λ ≤ ε

variable (E) in
structure Jets (α : Profile (FarGroup n)) (W : ℝ) where
  line : Maass.Curve (lin E) (FarGroup n) (FarGroup n)
  [isLine : line.IsLine]
  frame : Maass.Frame (lin E) (FarGroup n) (FarGroup n)
  mem : frame ∈ line.frames
  width : frame.width = W
  pos : 0 < α.mass
  wide : 2 * α.mass ≤ W

attribute [instance] Jets.isLine

namespace Jets
variable {α α' : Profile (FarGroup n)} {W : ℝ} (J : Jets E α W) (J' : Jets E α' W) (η δ M : ℝ) (B : Set (V n))

def N : (lin E).Sub Unit := J.frame.K 0
def K (a : V n) : (lin E).Sub Unit := J.frame.K (α.about (shift a))
def unit : ℝ := J.frame.unit * α.mass

def share (Λ : E) (a : V n) : ℝ := length η (J.K a) Λ / J.unit
def share₂ (Λ : E) (a b : V n) : ℝ := length η (J.K a ⊔ J'.K b) Λ / (J.unit * J'.unit)

def Sound (ν : Measure (V n)) : Prop :=
  ∀ Z Λ, On J.frame.sitesᶜ Z → IsLattice (J.N ⊓ Z) Λ → length η ⊥ Λ / rk J.N - δ * rk Z ≤ ∫ a, J.share η Λ a ∂ν

def Even : Prop := ∀ Z Λ, On J.frame.sitesᶜ Z → IsLattice (J.N ⊓ Z) Λ → ∃ m, TranslateVolumeLe B M {a | δ * rk Z < |J.share η Λ a - m|}

def Even₂ : Prop := ∀ Z Λ, On (J.frame.sites ∪ J'.frame.sites)ᶜ Z → IsLattice (J.N ⊓ J'.N ⊓ Z) Λ → ∀ d,
  ∃ m, TranslateVolumeLe B M {a | δ * rk Z < |J.share₂ J' η Λ a (a + d) - m|}

structure Large (Λ : E) : Prop extends IsLattice (J.N ⊓ J'.N) Λ where
  disjoint : Disjoint J.frame.sites J'.frame.sites
  large : (1 - δ) * (rk J.N * rk J'.N) ≤ length η ⊥ Λ

def Small (Λ : E) (a b : V n) : Prop := ∀ u ∈ B, ∀ u' ∈ B, J.share₂ J' η Λ (a + u) (b + u') ≤ δ

end Jets

instance ballSpace [HasPure E] (F : FunField (lin E) (FarGroup n)) [F.Line] [F.Closed] : Ball.Space F.Space := { n, A := F.Rat, L := F.laplacian }

def IsChainOf (A : Maass.Curve (lin E) (FarGroup n) (FarGroup n)) (c : Chain n) : Prop :=
  ∃ (L : Type) (_ : VField L) (_ : HasPure L) (φ : E →ᵥ L) (F : FunField (lin L) (FarGroup n)) (_ : F.Line) (_ : F.Closed) (e : A.Ext F.curve),
    e.pt 1 = 0 ∧ (∀ T ∈ A.frames, e.frame T ∈ F.var.frames) ∧ (∀ X : (lin E).Sub Unit, e.emb X = F.emb (linEmb φ.toOpHom X)) ∧
      c.fwd.green = Ball.shell F.Space

def Sparse (c : Chain n) (K : Set (V n)) (f : ℝ) : Prop := ∀ s, c.fwd.green s f (K \ {0}) = 0

def TranslateEnergyLe (c : Chain n) (K : Set (V n)) (φ : Ball.CompactlySupportedFunctions n) (H : ℝ) : Prop :=
  ∃ f, Sparse c K f ∧ ∀ t w, (∫ u, φ.cor φ u ∂c.fwd.green f t) - ∫ u, φ.cor φ (w + u) ∂c.fwd.green f t ≤ H

variable (n) in
def deep : Filter (Chain n × ℝ) := .generate {s | ∃ K, ∃ (φ : Ball.CompactlySupportedFunctions n) (ε : ℝ), IsCompact K ∧ φ.Nonneg ∧ Test.IsTest φ ∧ 0 < ε ∧
  s = {p | 0 < p.2 ∧ TranslateEnergyLe p.1 K φ (ε * p.2)}}

variable (α₀ : Profile (FarGroup n)) (U : Set (V n))

end FormsAsCovers.Blur.Curves
