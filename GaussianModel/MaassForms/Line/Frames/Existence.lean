import GaussianModel.MaassForms.Line.Frames.JetEstimates
import GaussianModel.MaassForms.Line.ReducedFrames
import GaussianModel.MaassForms.AdicConstants.Tensor

noncomputable section
namespace Maass.Line
open GaussianFoundations Adic Filter Topology Polynomial Matrix Module
variable {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] (F : Quadratic ℓ E)
  {k : Lin} [Tensor k] [Complete k] (𝒜 : Adic σ E k) {r : σ → ℤ} {w W : ℝ} {ι : σ → Type} [∀ i, Fintype (ι i)] {d : σ → ℕ}

namespace Fractions
variable {Y : ∀ i, Submodule E (ι i → E)}

def Near (Y : ∀ i, Submodule E (ι i → E)) : Cond E ι := fun x => ∃ y : ∀ i, ι i → E, (∀ i, y i ∈ Y i) ∧ Null fun i => x i - y i

variable (ℓ r) in
abbrev Density (d : σ → ℕ) (w : ℝ) : Prop := Tendsto (fun i => d i / ((ℓ : ℝ) ^ (2 * r i) * σ.N i)) σ.𝒰 (𝓝 w)

theorem size_pos (j : ℤ) (i) : 0 < (ℓ : ℝ) ^ j * σ.N i := mul_pos (radius_pos j) (Nat.cast_pos.2 (σ.N_pos i))

theorem Density.le {e} (h : Density ℓ r d w) (h' : Density ℓ r e W) (l : w < W) : ∀ᶠ i in σ.𝒰, d i ≤ e i :=
  (h.eventually_lt h' l).mono fun i l => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (size_pos _ i)).1 l.le)

end Fractions

namespace Poles
open Fractions
variable (P : Poles ℓ r W ι) (R : Chart ι) {g : σ → Shift ℓ} {D D' : Div ℓ} {x : ∀ i, ι i → E}

def Vanishes (g : σ → Shift ℓ) (D : Div ℓ) : Cond E ι := fun x =>
  ∀ C : ℝ, ∀ᶠ i in σ.𝒰, F.Small (P.order i) (orders (r i) (σ.N i) (g i • D)) (Real.exp (C * σ.N i)) (P.numerator F i (x i))

abbrev exact (g : σ → Shift ℓ) (d : σ → ℕ) (D : Div ℓ) (i) := (multiples (F.zeros (orders (r i) (σ.N i) (g i • D))) (d i)).comap (P.numerator F i)

def Narrow (g : σ → Shift ℓ) (d : σ → ℕ) (w : ℝ) : Prop :=
  ∀ D : Div ℓ, w < D.mass → ∀ x : ∀ i, ι i → E, (∀ i, (P.numerator F i (x i)).degree < d i) → P.Vanishes F g D x → Null x

variable (h : IsLevel ℓ σ r) (p : 0 < W) (n : 𝒜.top R ≠ ⊥)
include h p n

variable (t : Density ℓ r d w) (l : ∀ᶠ i in σ.𝒰, degreeLT E (d i) ≤ degreeLT E (P.order i).degree)
include t l

end Poles

end Maass.Line
