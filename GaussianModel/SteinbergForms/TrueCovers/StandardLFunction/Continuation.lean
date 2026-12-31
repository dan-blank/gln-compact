import GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.Convergence

noncomputable section
namespace SteinbergForms.Actual.Linear
open NumberField GaussianFoundations.Ideles Set
open MeasureTheory hiding integral

variable [Rank] {Φ : AdelicMatrices → ℂ} {φ : AdelicMatricesˣ → ℂ} {B : Set AdelicMatricesˣ} {s : ℂ}

def term (Φ : AdelicMatrices → ℂ) (φ : AdelicMatricesˣ → ℂ) (s : ℂ) (g : AdelicMatricesˣ) : ℂ := Φ g * (φ g * (size g : ℂ) ^ (s + m / 2))

theorem norm_term (g) : ‖term Φ φ s g‖ = ‖Φ g‖ * ‖φ g‖ * size g ^ (s.re + m / 2) := by
  simp [term, Complex.norm_cpow_eq_rpow_re_of_pos (size_pos g), mul_assoc]

structure Converges (Φ : AdelicMatrices → ℂ) (φ : AdelicMatricesˣ → ℂ) : Prop where
  rapid : IsRapid Φ
  continuous : Continuous φ
  bounded : ∃ C, ∀ g, ‖φ g‖ ≤ C

namespace Converges
variable (h : Converges Φ φ)
include h

theorem comp {u : AdelicMatricesˣ → AdelicMatricesˣ} (c : Continuous u) : Converges Φ fun g => φ (u g) := ⟨h.rapid, h.continuous.comp c, h.bounded.imp fun _ l _ => l _⟩

theorem continuous_term (s) : Continuous (term Φ φ s) := (h.rapid.continuous.comp Units.continuous_val).mul <| h.continuous.mul <|
  (Complex.continuous_ofReal.comp continuous_size).cpow continuous_const fun g => .inl (size_pos g)

theorem integrable (l : n + 1 < s.re) : Integrable (term Φ φ s) :=
  have ⟨C, b⟩ := h.bounded
  ((h.rapid.integrable (σ := s.re + m / 2) (lt_add_of_lt_of_nonneg l (by positivity))).mul_const C).mono' (h.continuous_term s).aestronglyMeasurable <|
    .of_forall fun g => by
      have := size_pos g
      rw [norm_term, mul_right_comm]; gcongr; exact b g

variable (o : MeasurableSet B) {r : ℝ} (p : 0 < r) (l : ∀ g ∈ B, r ≤ size g)
include o p l

end Converges

structure IsBounded (φ : AdelicMatricesˣ → ℂ) : Prop where
  continuous : Continuous φ
  bounded : ∃ C, ∀ g, ‖φ g‖ ≤ C
  left (δ g) : φ (global δ * g) = φ g

theorem IsBounded.dual (f : IsBounded φ) (b : IsBruhat Φ) (x) : Converges (transform Φ) fun g => φ (x * g⁻¹) :=
  .comp ⟨(isBruhat_iff.1 b).2, f.1, f.2⟩ (by fun_prop)

variable (f : IsBounded φ) (b : IsBalanced Φ) (x : AdelicMatricesˣ)
include f b

end SteinbergForms.Actual.Linear
