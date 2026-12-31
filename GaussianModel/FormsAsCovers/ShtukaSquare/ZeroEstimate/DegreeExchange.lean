import GaussianModel.QuaternionForms.Length.Matrix.Theorems

noncomputable section
namespace FormsAsCovers.Blur.Zero
open Finset QuaternionForms Matrix GaussianFoundations.Laurent
open scoped Kronecker ENNReal

variable {A A' E I J H : Type} [Ring A] [Ring A'] [VField E] {t : ℕ}

def kron (x : Fin t → Matrix I J A) : Matrix (Fin t → I) (Fin t → J) A := .of fun a b => (List.ofFn fun i => x i (a i) (b i)).prod

def low (n : ℝ) (X Y : Fin t → Matrix I J A) : Matrix (Fin t → I) (Fin t → J) A := ∑ S : Finset (Fin t) with #S ≤ n, kron (S.piecewise (X - Y) Y)

variable [Fintype I] [Fintype J] [Fintype H] {θ ε : ℝ} {β : Type*} [MulAction 𝔖 β] [Nominal β] {z : β}

theorem rks_tensor_le {a b : E} (h : a ⫫ b) (int : 0 ≤ v a) (θ r : ℝ) : rks r (a * b) ≤ rks θ a * rks r b + rks (r - θ) b := by
  obtain ⟨c, s, k⟩ := exists_splits_apart θ h
  rw [show a * b = a * c * b * a + (a - a * c * a) * b by rw [mul_assoc _ b, ← h.commute.eq]; noncomm_ring, ← s.rank_left,
    ← rks_idem_mul (h.mul k) s.idem_left s.left]
  exact (rks_add_le ..).trans (add_le_add (rks_mul_int_le int ..) (rks_mul_le_of_left s.rest ..))

variable {N : Fin t → Matrix Unit I E} {X Y : Fin t → Matrix I J E} (apart : Pairwise fun i j => (N i, X i, Y i) ⫫ (N j, X j, Y j))
  (near : ∀ i, Mx.rks θ (N i * (X i - Y i)) ≤ ε) (θ0 : 0 < θ) (ε0 : 0 < ε) (ε1 : ε ≤ 1)
include apart near θ0 ε0 ε1

end FormsAsCovers.Blur.Zero
