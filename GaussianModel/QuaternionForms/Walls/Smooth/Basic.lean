import GaussianModel.QuaternionForms.Walls.Smooth.ChainRule

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

variable {X X' X'' κ : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X''] {H H₁ : Set (X → ℝ≥0∞)} {H' : Set (X' → ℝ≥0∞)}
  {H'' : Set (X'' → ℝ≥0∞)} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {K U V : Set X} {f g φ ψ : X → ℝ} {u w : X → F} {h : X → ℝ≥0∞} {r : ℝ} {q : Form X} {c c' : Multiset (Form X)} {π : X' → X}

set_option linter.unusedSectionVars false
variable [MeasurableSpace X] [BorelSpace X] [T2Space X] [MeasurableSpace X'] [BorelSpace X'] [T2Space X']
variable [Boxed H]
open Elem

namespace Rules
variable {I : (X → ℝ) → Multiset (Form X) → ℝ} (C : Rules H I) {f' g' : X → ℝ}
include C

theorem binor_identity (t : Tests H φ (.mul f g ::ₘ .mul f' g' ::ₘ c)) :
    I φ (.mul f g ::ₘ .mul f' g' ::ₘ c) + I φ (.mul f g' ::ₘ .mul f' g ::ₘ c) + I φ (.mul f f' ::ₘ .mul g g' ::ₘ c) = 0 := by
  obtain ⟨a, t⟩ := tests_cons_iff.1 t
  obtain ⟨b, t⟩ := tests_cons_iff.1 t
  let S : AddSubsemigroup (X → ℝ) := ⟨{f | SmoothOn H f (tsupport φ)}, fun a b x i => (a x i).add (b x i)⟩
  have T (f g : S) {c} (t : Tests H φ c) : Tests H φ (.mul f g ::ₘ c) := tests_cons_iff.2 ⟨fun x i => ⟨f.2 x i, g.2 x i⟩, t⟩
  suffices ∀ B : S → S → S → S → ℝ, (∀ f g h k, B f g h k = B g f h k) → (∀ f g h k, B f g h k = B h k f g) →
      (∀ f f' g h k, B (f + f') g h k = B f g h k + B f' g h k) → (∀ f, B f f f f = 0) → ∀ f g h k, B f g h k + B f k h g + B f h g k = 0 from
    this (fun f g h k => I φ (.mul f g ::ₘ .mul h k ::ₘ c)) (fun f g h k => C.mul_comm (T f g (T h k t)))
      (fun _ _ _ _ => congrArg _ (Multiset.cons_swap ..)) (fun f f' g h k => C.mul_add (T h k t) f.2 f'.2 g.2) (fun f => C.parallel (T f f t))
      ⟨f, fun x i => (a x i).1⟩ ⟨g, fun x i => (a x i).2⟩ ⟨f', fun x i => (b x i).1⟩ ⟨g', fun x i => (b x i).2⟩
  intro B s w a₁ z f g h k
  have s' f g h k : B f g h k = B f g k h := by rw [w, s, w]
  have a₂ f f' g h k : B g (f + f') h k = B g f h k + B g f' h k := by rw [s, a₁, s f, s f']
  have a₃ f f' g h k : B h k (f + f') g = B h k f g + B h k f' g := by rw [w, a₁, w f, w f']
  have a₄ f f' g h k : B h k g (f + f') = B h k g f + B h k g f' := by rw [w, a₂, w g, w g]
  have e f g := (z (f + g)).trans (z f).symm
  have e₃ f g h := z (f + g + h)
  have e₄ := z (f + g + h + k)
  have e₂ := And.intro (And.intro (e f g) (And.intro (e f h) (e f k))) (And.intro (e g h) (And.intro (e g k) (e h k)))
  replace e₃ := And.intro (And.intro (e₃ f g h) (e₃ f g k)) (And.intro (e₃ f h k) (e₃ g h k))
  simp only [a₁, a₂, a₃, a₄, z] at e₂ e₃ e₄
  simp only [s, s', w] at e₂ e₃ e₄ ⊢
  linarith

theorem green (k : Carries H φ f) (b : SmoothOn H g (tsupport φ)) (e : AreHessians H c (tsupport φ)) :
    I φ (.mul f g ::ₘ c) = -I f (.hess g ::ₘ c) := by
  have t : Tests H φ c := ⟨k.1, fun q m x i => (e q m x i).smoothAt⟩
  have l : Carries H φ (f * g) := ⟨k.1, fun x i => (k.smooth x i).mul (b x i), fun n => (k.zero n).mono (by simp +contextual)⟩
  have z := C.parts (g := 1) l (fun _ _ => smoothAt_const) e
  rw [C.hess_affine (h := 1) ⟨l.isTest_right, fun q m x i => t.smooth q m x (l.tsupport_subset i)⟩ fun _ _ => affineAt_const, mul_one,
    C.hess_mul t k.smooth b, carries_mul k] at z
  linarith [C.parts k b e]

end Rules

end QuaternionForms.Walls
