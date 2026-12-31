import GaussianModel.Foundations.Motives.GaloisMarks.Means
import GaussianModel.Foundations.Motives.GaloisMarks.StripProfiles
import GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G] {I : Type*}
  {w : ℕ} {δ e ε ξ P H H' : ℝ} {N X : L.Sub Unit}

def shares (N : L.Sub Unit) (x : I → L.Sub Unit) (t : Term I) : ℝ := (rk (t.eval fun i => x i ⊔ N) - rk N) / (1 - rk N)

def Light (H : ℝ) (N X : L.Sub Unit) : Prop := Tracks (H * (1 - rk N)) (X ⊔ N) fun v a => redAt v a X ⊔ redAt v a N

namespace Light

theorem mono (h : Light H N X) (l : H ≤ H') : Light H' N X := Tracks.le h (mul_le_mul_of_nonneg_right l (sub_nonneg.2 (rk_le_one N)))

theorem of_ht (x : Bdl X) (n : Bdl N) (l : ht X + ht N - ht (X ⊓ N) ≤ H * (1 - rk N)) : Light H N X :=
  ⟨Bdl.sup x n, (cost_lengthBound_sup x n).mono (by linarith) fun v _ a _ => by simp [dist_of_le ((redAt v a).sup_le X N)]⟩

theorem of_trimmed (x : Trimmed H X) (p : 0 ≤ H) (n : Bdl N) (l : ht N ≤ H' * (1 - rk N)) : Light (H + H') N X := of_ht x.bdl n <| by
  have := x.ht_sub_ht_inf_le_mul_exc n; grw [exc, rk_le_one (X ⊔ N)] at this; linarith

theorem of_indep (i : Indep X N) (x : Bdl X) (n : Bdl N) (k : ht X ≤ H) (l : ht N ≤ H' * (1 - rk N)) : Light (H + H') N X := of_ht x n <| by
  rw [i.ht_inf x n]; nlinarith [rk_le_one N, rk_nonneg X, ht_nonneg n]

theorem of_le (k : N ≤ X) (x : Bdl X) (l : ht X ≤ H * (1 - rk N)) : Light H N X := by
  simpa only [Light, sup_eq_left.2 k, fun v a => sup_eq_left.2 ((redAt v a).mono k)] using (Tracks.leaf x).le l

theorem tracks {x : I → L.Sub Unit} (h : ∀ i, Light H N (x i)) (t : Term I) :
    Tracks (t.size * (H * (1 - rk N))) (t.eval fun i => x i ⊔ N) fun v a => t.eval fun i => redAt v a (x i) ⊔ redAt v a N := by
  induction t with
  | leaf i => exact Tracks.le (h i) (by simp)
  | sup s t a b => exact (a.sup b).le (add_mul ..).ge
  | inf s t a b => exact (a.inf b).le (add_mul ..).ge

end Light

structure Short (w : ℕ) (δ e : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1 / 10
  ge : (w : ℝ)⁻¹ ≤ δ
  thick : 0 < e
  thin : 2 * e ≤ w
  deep : (w : ℝ)⁻¹ ≤ e

theorem Short.fits (s : Short w δ e) : Fits w (δ * (1 + δ)) (e * (1 + δ)) := by obtain ⟨⟩ := s; constructor <;> nlinarith

abbrev Strips.Kb (A : Strips D G) (w : ℕ) (δ e ξ : ℝ) (g : G) := A.K w ξ (δ * (1 + δ)) (e * (1 + δ)) g

end GaussianFoundations.Motives.Marks
