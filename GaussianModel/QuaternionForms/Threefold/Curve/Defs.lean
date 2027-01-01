import GaussianModel.QuaternionForms.Walls.Smooth.Defs

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Quaternion

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] (H : Set (X → ℝ≥0∞)) (U : Set X)

structure TestOn (φ : X → ℝ) (U : Set X) : Prop extends IsTest φ where
  subset : tsupport φ ⊆ U

structure Cut where
  Ω (φ f g : X → ℝ) : ℍ
  Δ (φ f : X → ℝ) : ℝ
  isRegion : IsRegion H U
  measure_Ω (f g) : IsMeasureOn (Ω · f g) {x ∈ U | SmoothAt H f x ∧ SmoothAt H g x}
  measure_Δ (f) : IsMeasureOn (Δ · f) {x ∈ U | SmoothAt H f x}
  star_Ω {φ f g} : TestOn φ U → SmoothOn H f (tsupport φ) → SmoothOn H g (tsupport φ) → star (Ω φ f g) = Ω φ g f
  nonneg {κ : Type} [Fintype κ] {φ} {f : κ → X → ℝ} (c : κ → ℍ) : TestOn φ U → 0 ≤ φ → (∀ a, SmoothOn H (f a) (tsupport φ)) →
    0 ≤ (∑ a, ∑ b, star (c a) * Ω φ (f a) (f b) * c b).re
  Δ_affine {φ h} : TestOn φ U → (∀ x ∈ tsupport φ, AffineAt H h x) → Δ φ h = 0
  chain {κ : Type} [Fintype κ] [DecidableEq κ] {φ f : X → ℝ} {h : κ → X → ℝ} {Φ : (κ → ℝ) → ℝ} : TestOn φ U →
    (∀ a, SmoothOn H (h a) (tsupport φ)) → ContDiff ℝ ∞ Φ → (∀ x ∈ tsupport φ, f =ᶠ[boxes H x] fun y => Φ (h · y)) →
      (∀ g, SmoothOn H g (tsupport φ) → Ω φ f g = ∑ a, Ω (fun x => φ x * pd a Φ (h · x)) (h a) g) ∧
      Δ φ f = ∑ a, Δ (fun x => φ x * pd a Φ (h · x)) (h a) + ∑ a, ∑ b, (Ω (fun x => φ x * pd a (pd b Φ) (h · x)) (h a) (h b)).re
  energy_le {φ K} : TestOn φ U → (∀ x ∈ tsupport φ, K ∈ boxes H x) → ∃ C, ∀ h ε, AffineOn H h K → (∀ x ∈ K, |h x| ≤ ε) → ‖Ω φ h h‖ ≤ C * ε ^ 2

variable {H U}

def Cut.IsCurve (Y : Cut H U) : Prop := ∀ ⦃φ f g⦄, Carries H φ f → tsupport φ ⊆ U → SmoothOn H g (tsupport φ) → Y.Ω φ f g = (-Y.Δ f g : ℝ)

def Vec : Type := lp (fun _ : ℕ => ℍ) 2

instance : NormedAddCommGroup Vec := inferInstanceAs (NormedAddCommGroup (lp (fun _ : ℕ => ℍ) 2))
instance : InnerProductSpace ℝ Vec := inferInstanceAs (InnerProductSpace ℝ (lp (fun _ : ℕ => ℍ) 2))
instance : CompleteSpace Vec := inferInstanceAs (CompleteSpace (lp (fun _ : ℕ => ℍ) 2))
instance : Module ℍᵐᵒᵖ Vec := inferInstanceAs (Module ℍᵐᵒᵖ (lp (fun _ : ℕ => ℍ) 2))
instance : IsBoundedSMul ℍᵐᵒᵖ Vec := inferInstanceAs (IsBoundedSMul ℍᵐᵒᵖ (lp (fun _ : ℕ => ℍ) 2))
instance : MeasurableSpace Vec := borel _
instance : BorelSpace Vec := ⟨rfl⟩

def Vec.coord (α : Vec) : ℕ → ℍ := (α : lp (fun _ : ℕ => ℍ) 2).1

def herm (α β : Vec) : ℍ := ∑' n, star (α.coord n) * β.coord n

structure Cut.Gradient (Y : Cut H U) where
  μ : Measure X
  d : (X → ℝ) → X → Vec
  Δ : (X → ℝ) → X → ℝ
  [finite : IsFiniteMeasure μ]
  [regular : μ.Regular]
  ae_mem : ∀ᵐ x ∂μ, x ∈ U
  minimal : ∀ᵐ x ∂μ, ∃ h ∈ H, d (fun x => (h x).toReal) x ≠ 0
  measurable_d (f) : Measurable (d f)
  measurable_Δ (f) : Measurable (Δ f)
  junk {f x} : ¬(x ∈ U ∧ SmoothAt H f x) → d f x = 0 ∧ Δ f x = 0
  memLp_d {f K} : IsCompact K → K ⊆ U → SmoothOn H f K → MemLp (d f) 2 (μ.restrict K)
  integrableOn_Δ {f K} : IsCompact K → K ⊆ U → SmoothOn H f K → IntegrableOn (Δ f) K μ
  Ω_eq {φ f g} : TestOn φ U → SmoothOn H f (tsupport φ) → SmoothOn H g (tsupport φ) → Y.Ω φ f g = ∫ x, φ x • herm (d f x) (d g x) ∂μ
  Δ_eq {φ f} : TestOn φ U → SmoothOn H f (tsupport φ) → Y.Δ φ f = ∫ x, φ x * Δ f x ∂μ

attribute [instance] Cut.Gradient.finite Cut.Gradient.regular
attribute [fun_prop] Cut.Gradient.measurable_d Cut.Gradient.measurable_Δ

variable {X' X'' : Type} [TopologicalSpace X'] [MeasurableSpace X'] {H' : Set (X' → ℝ≥0∞)} {U' : Set X'}
  [TopologicalSpace X''] [MeasurableSpace X''] {H'' : Set (X'' → ℝ≥0∞)} {U'' : Set X''}

structure Cut.Enlarges (Y' : Cut H' U') (Y : Cut H U) (π : X' → X) (θ : ℍ ≃ₐ[ℝ] ℍ) : Prop where
  pulls : Pulls π H' H
  proper : IsProperMap π
  subset : π ⁻¹' U ⊆ U'
  Ω_eq {φ f g} : TestOn φ U → SmoothOn H f (tsupport φ) → SmoothOn H g (tsupport φ) → Y'.Ω (φ ∘ π) (f ∘ π) (g ∘ π) = θ (Y.Ω φ f g)
  Δ_eq {φ f} : TestOn φ U → SmoothOn H f (tsupport φ) → Y'.Δ (φ ∘ π) (f ∘ π) = Y.Δ φ f

structure Cut.IsFibreProduct (W : Cut H'' U'') (Y : Cut H U) (Y' : Cut H' U') (π : X'' → X) (π' : X'' → X') (η : X → ℝ) (η' : X' → ℝ) : Prop where
  pulls : Pulls π H'' H
  pulls' : Pulls π' H'' H'
  proper : IsProperMap fun x => (π x, π' x)
  subset : π ⁻¹' U ∩ π' ⁻¹' U' ⊆ U''
  smooth : SmoothOn H η U
  smooth' : SmoothOn H' η' U'
  left {φ φ' f g} : TestOn φ U → TestOn φ' U' → SmoothOn H f (tsupport φ) → SmoothOn H g (tsupport φ) →
    W.Ω (φ ∘ π * φ' ∘ π') (f ∘ π) (g ∘ π) = (Y'.Ω φ' η' η').re • Y.Ω φ f g ∧ W.Δ (φ ∘ π * φ' ∘ π') (f ∘ π) = (Y'.Ω φ' η' η').re * Y.Δ φ f
  right {φ φ' f g} : TestOn φ U → TestOn φ' U' → SmoothOn H' f (tsupport φ') → SmoothOn H' g (tsupport φ') →
    W.Ω (φ ∘ π * φ' ∘ π') (f ∘ π') (g ∘ π') = (Y.Ω φ η η).re • Y'.Ω φ' f g ∧ W.Δ (φ ∘ π * φ' ∘ π') (f ∘ π') = (Y.Ω φ η η).re * Y'.Δ φ' f
  mixed {φ φ' f g} : TestOn φ U → TestOn φ' U' → SmoothOn H f (tsupport φ) → SmoothOn H' g (tsupport φ') →
    W.Ω (φ ∘ π * φ' ∘ π') (f ∘ π) (g ∘ π') = Y.Ω φ f η * Y'.Ω φ' η' g

end QuaternionForms.Walls
