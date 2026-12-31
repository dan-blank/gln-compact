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

theorem Density.nonneg (h : Density ℓ r d w) : 0 ≤ w := ge_of_tendsto' h fun _ => by positivity

theorem Density.le {e} (h : Density ℓ r d w) (h' : Density ℓ r e W) (l : w < W) : ∀ᶠ i in σ.𝒰, d i ≤ e i :=
  (h.eventually_lt h' l).mono fun i l => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (size_pos _ i)).1 l.le)

end Fractions

namespace Poles
open Fractions
variable (P : Poles ℓ r W ι) (R : Chart ι) {g : σ → Shift ℓ} {D D' : Div ℓ} {x : ∀ i, ι i → E}

abbrev coords : Coords σ E := ⟨ι, R, P.numerator F, P.numerator_injective F⟩

def Vanishes (g : σ → Shift ℓ) (D : Div ℓ) : Cond E ι := fun x =>
  ∀ C : ℝ, ∀ᶠ i in σ.𝒰, F.Small (P.order i) (orders (r i) (σ.N i) (g i • D)) (Real.exp (C * σ.N i)) (P.numerator F i (x i))

abbrev exact (g : σ → Shift ℓ) (d : σ → ℕ) (D : Div ℓ) (i) := (multiples (F.zeros (orders (r i) (σ.N i) (g i • D))) (d i)).comap (P.numerator F i)

def Narrow (g : σ → Shift ℓ) (d : σ → ℕ) (w : ℝ) : Prop :=
  ∀ D : Div ℓ, w < D.mass → ∀ x : ∀ i, ι i → E, (∀ i, (P.numerator F i (x i)).degree < d i) → P.Vanishes F g D x → Null x

variable {F P} in
theorem Vanishes.sup (h : P.Vanishes F g D x) (h' : P.Vanishes F g D' x) : P.Vanishes F g (D ⊔ D') x := fun C => by
  filter_upwards [h C, h' C] with i h h' b s l
  rw [show g i • (D ⊔ D') = g i • D ⊔ g i • D' from rfl, orders_sup] at l
  exact (lt_max_iff.1 l).elim (h b s) (h' b s)

theorem null_of_vanishes {κ} (Q : Poles ℓ r w κ) (h : Tendsto r σ.𝒰 atTop) (l : w < D.mass) (v : P.Vanishes F g D x)
    (deg : ∀ᶠ i in σ.𝒰, (P.numerator F i (x i)).degree < ((Q.order i).degree : ℕ))
    (e : ∀ i, ∃ c ≥ 0, ∀ b ∈ disc ℓ (r i), F.gauss b 0 (F.zeros (P.order i)) = c * F.gauss b 0 (F.zeros (Q.order i))) : Null x := by
  obtain ⟨A, a⟩ := Q.exists_determines F h bot_le (.inl rfl) l
  obtain ⟨B, b⟩ := P.norm_le F
  refine null_iff.2 fun C => ?_
  filter_upwards [a, b, v (C - B - A), deg] with i a b v deg
  obtain ⟨c, p, e⟩ := e i
  obtain ⟨z, -, le, -, a⟩ := a (g i)
  refine (b _ (Real.exp (A * σ.N i) * Real.exp ((C - B - A) * σ.N i)) (by positivity) fun b m => ?_).trans_eq (by simp only [← Real.exp_add]; ring_nf)
  refine (a _ deg (Real.exp ((C - B - A) * σ.N i) * c) (by positivity) (.mono (fun b s l => ?_) le) b m).trans_eq (by rw [e b m]; ring)
  rw [mul_assoc, ← e b (of_orders_ne_zero (Nat.ne_zero_of_lt l)).1]; exact v b s l

theorem narrow (h : Tendsto r σ.𝒰 atTop) (g) : P.Narrow F g (fun i => (P.order i).degree) W :=
  fun _ l _ d v => P.null_of_vanishes F P h l v (.of_forall d) fun _ => ⟨1, by simp⟩

variable (h : IsLevel ℓ σ r) (p : 0 < W) (n : 𝒜.top R ≠ ⊥)
include h p n

variable (t : Density ℓ r d w) (l : ∀ᶠ i in σ.𝒰, degreeLT E (d i) ≤ degreeLT E (P.order i).degree)
include t l

end Poles

end Maass.Line
