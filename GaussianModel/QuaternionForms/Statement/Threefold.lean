import GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Defs
import GaussianModel.QuaternionForms.Threefold.MooreDeterminant

noncomputable section
namespace QuaternionForms.Threefold
open Walls Variety Set MeasureTheory
open scoped ContDiff Quaternion

section
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] (H : Set (X → ENNReal)) (U : Set X) (Γ : (φ f g : X → ℝ) → ℝ) (Δ : (φ f : X → ℝ) → ℝ)
  (Ω : (φ f g : X → ℝ) → ℍ)

def Test (φ : X → ℝ) : Prop := IsTest φ ∧ tsupport φ ⊆ U

def Smooth (φ f : X → ℝ) : Prop := SmoothOn H f (tsupport φ)

structure IsHermitian : Prop where
  measure (f g) : IsMeasureOn (Ω · f g) {x ∈ U | SmoothAt H f x ∧ SmoothAt H g x}
  laplacian (f) : IsMeasureOn (Δ · f) {x ∈ U | SmoothAt H f x}
  re {φ f g} : Test U φ → Smooth H φ f → Smooth H φ g → (Ω φ f g).re = Γ φ f g
  conj {φ f g} : Test U φ → Smooth H φ f → Smooth H φ g → star (Ω φ f g) = Ω φ g f
  linear {n : ℕ} {φ f g} {h : Fin n → X → ℝ} {Φ : (Fin n → ℝ) → ℝ} : Test U φ → (∀ a, Smooth H φ (h a)) → Smooth H φ g → ContDiff ℝ ∞ Φ →
    (∀ x ∈ tsupport φ, f =ᶠ[boxes H x] fun y => Φ (h · y)) → Ω φ f g = ∑ a, Ω (fun x => φ x * pd a Φ (h · x)) (h a) g
  nonneg {n : ℕ} {φ} {f : Fin n → X → ℝ} (c : Fin n → ℍ) : Test U φ → 0 ≤ φ → (∀ a, Smooth H φ (f a)) →
    0 ≤ (∑ a, ∑ b, star (c a) * Ω φ (f a) (f b) * c b).re
  green {φ f g} : Test U φ → Carries H φ f → Smooth H φ g → Ω φ f g = (-Δ f g : ℝ)
  exists_carries {f} : HasCompactSupport f → tsupport f ⊆ U → Smooth H f f → ∀ g, Smooth H f g → ∃ φ, Test U φ ∧ Carries H φ f ∧ Smooth H φ g

end

variable (E : Type) [VField E]

structure Curve where
  {R ι : Type}
  [ring : NRing R]
  [lines : Fintype ι]
  Z : Variety (𝒪 E) R ι
  U : Set (Z.space (.ground E))
  c : Multiset (Form (Z.space (.ground E)))
  w : Z.space (.ground E) → ℝ
  isRegion : IsRegion (Z.coords _) U
  card : c.card + 1 = Fintype.card ι
  positive : IsCut (Z.coords _) c U
  hessians : AreHessians (Z.coords _) c U
  smooth_weight : SmoothOn (Z.coords _) w U
  weight_nonneg : ∀ x ∈ U, 0 ≤ w x
  energy_weight (φ) : IsTest φ → tsupport φ ⊆ U → Z.inter _ φ (.sq w ::ₘ c) = 0

attribute [instance] Curve.ring Curve.lines

namespace Curve
variable {E} (Y : Curve E)

abbrev Fn : Type := Y.Z.space (.ground E) → ℝ

def Test (φ : Y.Fn) : Prop := IsTest φ ∧ tsupport φ ⊆ Y.U

def Smooth (φ f : Y.Fn) : Prop := SmoothOn (Y.Z.coords _) f (tsupport φ)

def Γ (φ f g : Y.Fn) : ℝ := Y.Z.inter _ (φ * Y.w) (.mul f g ::ₘ Y.c)

def Δ (φ f : Y.Fn) : ℝ := Y.Z.inter _ (φ * Y.w) (.hess f ::ₘ Y.c)

abbrev IsHermitian (Ω : (φ f g : Y.Fn) → ℍ) : Prop := Threefold.IsHermitian (Y.Z.coords _) Y.U Y.Γ Y.Δ Ω

structure Extends {E' : Type} [VField E'] (j : E →ᵥ E') (Y' : Curve E') (p : Y'.Z.space (.ground E') → Y.Z.space (.ground E)) : Prop where
  hom : ∃ π : Y.Z.Hom Y'.Z, π.base = j.int ∧ Function.Surjective π.line ∧ ∀ x, (p x).1 = x.1.comap π.ring
  U : Y'.U = p ⁻¹' Y.U
  c : Y'.c = Y.c.map (.comap p)
  w : Y'.w = Y.w ∘ p

end Curve

variable {E} in
structure Product {n : ℕ} (Y : Fin n → Curve E) where
  {R ι : Type}
  [ring : NRing R]
  [lines : Fintype ι]
  Z : Variety (𝒪 E) R ι
  π (j) : (Y j).Z.Hom Z
  isProduct : IsProduct π
  base (j) : (π j).base = .id _
  map (j) : Z.space (.ground E) → (Y j).Z.space (.ground E)
  coe_map (j x) : (map j x).1 = x.1.comap (π j).ring

attribute [instance] Product.ring Product.lines

variable {E} in
def Product.inter {n : ℕ} {Y : Fin n → Curve E} (P : Product Y) (φ : ∀ j, (Y j).Fn) (q : Fin n → Form (P.Z.space (.ground E))) : ℝ :=
  P.Z.inter _ (∏ j, (φ j * (Y j).w) ∘ P.map j) (Finset.univ.val.map q + ∑ j, (Y j).c.map (.comap (P.map j)))

variable {E} in
def Product.integral {n : ℕ} {Y : Fin n → Curve E} (P : Product Y) (q : Fin n → Form (P.Z.space (.ground E)))
    (Φ : (∀ j, (Y j).Z.space (.ground E)) → ℝ) : ℝ :=
  P.Z.inter _ (fun x => Φ (P.map · x) * ∏ j, (Y j).w (P.map j x)) (Finset.univ.val.map q + ∑ j, (Y j).c.map (.comap (P.map j)))

structure Forms where
  D : Subalgebra ℝ ℍ
  Ω (Y : Curve E) (φ f g : Y.Fn) : ℍ
  threefold : Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨ Nonempty (D ≃ₐ[ℝ] ℍ)
  isHermitian (Y : Curve E) : Y.IsHermitian (Ω Y)
  span : Submodule.span ℝ {a | ∃ (Y : Curve E) (φ f g : Y.Fn), Y.Test φ ∧ Y.Smooth φ f ∧ Y.Smooth φ g ∧ Ω Y φ f g = a} = D.toSubmodule
  moore {n : ℕ} {Y : Fin n → Curve E} (P : Product Y) {φ : ∀ j, (Y j).Fn} {f : Fin n → ∀ j, (Y j).Fn} : (∀ j, (Y j).Test (φ j)) →
    (∀ i j, (Y j).Smooth (φ j) (f i j)) → P.inter φ (fun i => .sq (∑ j, f i j ∘ P.map j)) = moore fun j i k => Ω (Y j) (φ j) (f i j) (f k j)
  circle {n : ℕ} {Y : Fin (n + 1) → Curve E} (P : Product Y) {φ f g : ∀ j, (Y j).Fn} :
    (∀ j, (Y j).Test (φ j) ∧ (Y j).Smooth (φ j) (f j) ∧ (Y j).Smooth (φ j) (g j)) →
      (List.ofFn fun j => Ω (Y j) (φ j) (f j) (g j)).prod.re = (-2) ^ n * P.inter φ fun j => .mul (g j ∘ P.map j) (f (j + 1) ∘ P.map (j + 1))

end QuaternionForms.Threefold
