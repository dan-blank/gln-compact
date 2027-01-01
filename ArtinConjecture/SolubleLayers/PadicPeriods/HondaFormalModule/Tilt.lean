import ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.Logarithm
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.TeichmullerMap
noncomputable section
namespace ArtinSoluble.P.Honda
open Filter Topology Phase Finset
variable {p f : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  {B : Boundary p C} {x y : B.T} {u v : C} {r : ℝ}

theorem mixed (B : Boundary p C) (hf : 2 ≤ f) : Mixed p f C :=
  ⟨hf, norm_pos_iff.1 (by rw [B.norm_prime_eq_inv₈]; exact inv_pos.2 pR0), by rw [B.norm_prime_eq_inv₈]; exact inv_lt_one_of_one_lt₀ pR⟩

def SharpCongruentModP (x : B.T) (u : C) : Prop := ‖x‖ ≤ 1 ∧ ‖B.sharp x - u‖ ≤ ‖(p : C)‖

namespace SharpCongruentModP
theorem self (h : ‖x‖ ≤ 1) : SharpCongruentModP x (B.sharp x) := ⟨h, by simp⟩
theorem one : SharpCongruentModP (1 : B.T) 1 := by simp [SharpCongruentModP]
theorem le_iff (h : SharpCongruentModP x u) (hr : ‖(p : C)‖ ≤ r) : ‖x‖ ≤ r ↔ ‖u‖ ≤ r := by
  rw [← B.norm_sharp]; exact ⟨nle (norm_sub_rev _ u ▸ h.2.trans hr), nle (h.2.trans hr)⟩
theorem le (h : SharpCongruentModP x u) : ‖u‖ ≤ 1 := (h.le_iff (mixed B le_rfl).lt.le).1 h.1
theorem right (h : SharpCongruentModP x u) (e : ‖u - v‖ ≤ ‖(p : C)‖) : SharpCongruentModP x v := ⟨h.1, norm_sub_le_trans_ultrametric₂ h.2 e⟩
theorem add (h : SharpCongruentModP x u) (k : SharpCongruentModP y v) : SharpCongruentModP (x + y) (u + v) :=
  ⟨norm_add_le_of_le_ultrametric₄ h.1 k.1, norm_sub_le_trans_ultrametric₂ (b := B.sharp x + B.sharp y) (((B.teich 0).add' h.1 k.1).trans B.norm_prime_eq_inv₈.ge) (by rw [add_sub_add_comm]; exact norm_add_le_of_le_ultrametric₄ h.2 k.2)⟩
theorem sub (h : SharpCongruentModP x u) (k : SharpCongruentModP y v) : SharpCongruentModP (x - y) (u - v) := ⟨norm_sub_le_of_le_ultrametric₂ h.1 k.1, by
  refine le_of_eq_of_le (congrArg norm ?_) (norm_sub_le_of_le_ultrametric₂ h.2 ((self (norm_sub_le_of_le_ultrametric₂ h.1 k.1)).add k).2); rw [sub_add_cancel]; ring⟩
theorem mul (h : SharpCongruentModP x u) (k : SharpCongruentModP y v) : SharpCongruentModP (x * y) (u * v) := ⟨nmul h.1 k.1, by rw [map_mul]; exact norm_mul_sub_mul_le (self h.1).le k.le h.2 k.2⟩
theorem dist (h : SharpCongruentModP x u) (k : SharpCongruentModP y u) : ‖x - y‖ ≤ ‖(p : C)‖ := ((h.sub k).le_iff le_rfl).2 (by simp)
theorem left (h : SharpCongruentModP x u) (e : ‖y - x‖ ≤ ‖(p : C)‖) : SharpCongruentModP y u := by
  simpa using h.add (y := y - x) (v := 0) ⟨e.trans (mixed B le_rfl).lt.le, by simpa [B.norm_sharp]⟩
end SharpCongruentModP

theorem norm_frobenius_le_one₂ (h : ‖x‖ ≤ 1) (l : ℤ) : ‖frobeniusZPow p l x‖ ≤ 1 := by rw [norm_frobeniusIterate]; exact Real.rpow_le_one (norm_nonneg _) h (by positivity)
theorem root_le (n : ℕ) : ‖frobeniusZPow p (-n) x - frobeniusZPow p (-n) y‖ ≤ ‖(p : C)‖ ↔ ‖x - y‖ ≤ ‖(p : C)‖ ^ p ^ n := by
  rw [← map_sub, ← pow_le_pow_iff_left₀ (n := p ^ n) (norm_nonneg _) (norm_nonneg _) q_ne, ← norm_pow, frobenius_pow_prime_pow]; simp

theorem root_succ (n : ℕ) (x : B.T) : frobeniusZPow p (-(n + 1 : ℕ)) x ^ p = frobeniusZPow p (-n) x := by rw [← frobenius_one_eq_pow, frobenius_frobenius]; simp

theorem small (B : Boundary p C) : Tendsto (fun n : ℕ => ‖(p : C)‖ ^ p ^ n) atTop (𝓝 0) :=
  pow_tendsto (norm_nonneg _) (mixed B le_rfl).lt (pow_right_strictMono₀ hp.1.one_lt)

variable (B)
theorem exists_roots {u : ℕ → C} (h : ∀ n, u (n + 1) ^ p = u n) : ∃ x, ∀ n : ℕ, B.sharp (frobeniusZPow p (-n) x) = u n :=
  (B.sharp_surj u h).imp fun x hx n => by
    rw [← hx]; congr 1
    rw [RingEquiv.eq_symm_apply, iterateFrobeniusEquiv_def, frobenius_pow_prime_pow]; simp

instance completeT : CompleteSpace B.T := by
  have M := mixed B le_rfl
  refine Metric.complete_of_convergent_controlled_sequences (fun n => ‖(p : C)‖ ^ p ^ n) (fun _ => pow_pos M.pos _) fun u hu => ?_
  simp only [dist_eq_norm] at hu
  have h1 n l := SharpCongruentModP.self (norm_frobenius_le_one₂ (p := p) ((hu 0 n 0 n.zero_le le_rfl).le.trans (by simpa using M.lt.le)) l)
  choose z hz hz' using fun n : ℕ => exists_lim_pow (u := fun k => B.sharp (frobeniusZPow p (-n) (u (k + n) - u 0))) M.pos.le M.lt (shift_mono 1) fun k => by
    have e := ((h1 (k + n) _).left ((root_le (x := u (k + 1 + n) - u 0) (k + n)).2 (by simpa using (hu _ (k + 1 + n) _ (by omega) le_rfl).le))).2
    have := (M.pow_sub (h1 _ _).le (h1 _ _).le e (le_refl k)).trans (mul_le_mul_of_nonneg_left e (by positivity))
    rwa [← map_pow, ← map_pow B.sharp, frobenius_pow_prime_pow, frobenius_pow_prime_pow, show (k : ℤ) + -(k + n : ℕ) = -n by omega] at this
  replace hz (n : ℕ) := (tendsto_add_atTop_iff_nat (f := fun k => B.sharp (frobeniusZPow p (-n) (u k - u 0))) n).1 (hz n)
  obtain ⟨x, hx⟩ := exists_roots B (u := z) fun n => tendsto_nhds_unique (((hz (n + 1)).pow p).congr fun k => by rw [← map_pow, root_succ]) (hz n)
  refine ⟨u 0 + x, tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) (small B))⟩
  have := (h1 n (-n)).right (v := z n) (by rw [norm_sub_rev]; simpa using hz' n 0)
  rw [← hx] at this
  rw [← sub_sub, ← root_le]
  exact this.dist (.self (B.norm_sharp _ ▸ this.le))

end ArtinSoluble.P.Honda
