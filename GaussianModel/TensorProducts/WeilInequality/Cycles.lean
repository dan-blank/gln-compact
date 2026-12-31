import GaussianModel.TensorProducts.WeilInequality.Profiles
import GaussianModel.TensorProducts.Hodge.Main
import GaussianModel.TensorProducts.Polarisation.Main
import GaussianModel.TensorProducts.Base.Main
import GaussianModel.TensorProducts.Base.IntervalClusters

noncomputable section
namespace GaussianTensorProducts.WeilInequalityCycles
open Grand Grand.Limit Real Theory Finset Filter Number
open Hodge hiding Cycles

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [DecidableEq I] [Setting I n P] [Nonempty I] {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ}
  {A : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ} {ρ C₀ : ℝ} {q M c : ℕ} {R L Q ω : ι → ℝ} {φ : Bool → ι → ℝ → ℝ} {t : Bool → ι → ℝ} {𝒮 : Theory R P}

instance {Λ : Type} [Fintype Λ] : NeZero (count Λ) := ⟨Nat.succ_ne_zero _⟩

open Classical in
def primes (M q c : ℕ) (r l : ℝ) : Finset ℕ := {a ∈ Iic ⌊big l ^ 2⌋₊ | a.Prime ∧ a ∈ goodPrimes M q c r}

theorem mem_primes {r l} {a : ℕ} : a ∈ primes M q c r l ↔ a.Prime ∧ a ≤ big l ^ 2 ∧ a ∈ goodPrimes M q c r := by
  simp [primes, Nat.le_floor_iff (sq_nonneg (big l)), and_left_comm]

theorem le_big_sq (l : ℝ) : l ≤ big l ^ 2 := (le_big l).trans (le_self_pow₀ (one_le_big l) two_ne_zero)

omit [Nonempty I] in
theorem bounded_site (bt : ∀ σ, Bounded R fun i => exp |t σ i|) (a) : Bounded R fun i => exp |site n q t i a| :=
  bounded_exp (bt a.1) 1 |a.2 * log q| fun _ => (abs_add_le ..).trans (by simp)

variable {f : Fixed P F A ρ M q c} {m : Mild R f fun j : Bool × Slot n => j.2 * log q} {χ : Bool × Slot n → ι → ℝ → ℂ}
  {pr : ∀ j : Bool × Slot n, IsProfile R (fun _ => j.2 * log q) (χ j)}

theorem sits (l : m.Large pr t (fun a i => site n q t i a) C₀ L 𝒮) (bt : ∀ σ, Bounded R fun i => exp |t σ i|) (bL : Bounded R L) (bQ : Bounded R Q) (bω : Bounded R ω)
    (range : ∀ a i, |site n q t i a| + 1 ≤ log (big (L i))) (mem : ∀ i, q ∈ primes M q c (R i) (L i)) (large : ∀ i, exp (log (big (L i)) + 1) ≤ Q i)
    (le : ∀ i, Q i ≤ ω i) (far : ∀ i, 2 * C₀ ≤ ω i) (st : ∀ i, Stumps P ρ (site n q t i) (log (big (L i))) (primes M q c (R i) (L i)) (Q i) (ω i)) :
    (m.seed pr).Sits 𝒮 t st (fun _ => q) (fun i => 2 * Q i) (fun σ j => (σ, j.2)) (fun a i p => actual ρ (a.2 * log q) (badPrimes M q c (R i)) (flow (t a.1 i) p))
      fun a i => core F ρ (R i) (site n q t i a) := by
  have r := f.pos
  have good (i) : 𝒮.good i = _ := congrFun l.good i
  have near {i p a} (h : p ∈ 𝒮.good i) : p ∈ core F ρ (R i) a → p ∈ near ρ a := let ⟨_, _, _, z⟩ := good i ▸ h; core_near r z
  refine ⟨?_, ⟨l.roofed, fun i => good i ▸ (places_le i).trans five_le, fun i a => by linarith [range a i, f.small], fun _ _ _ => near, fun i a p g h => ?_,
    fun _ _ _ h => (l.outside h).ge⟩, fun a => ⟨?_, fun i => by linarith [range a i], large, le, fun _ => le_rfl, bω, by bounded, mem⟩,
    fun _ _ _ _ => by simp [strip_flow, site, add_comm], fun _ _ _ _ => rfl, fun σ j i p g h => ?_⟩
  · simpa only [div_mul_eq_mul_div] using l.apart (bL.big.pow 2) (fun _ _ => mem_primes.1) (fun _ _ a b d => mem_primes.2 ⟨a, d, b⟩) (bω.div_const 2)
      fun i => by linarith [far i]
  · obtain ⟨_, -, k⟩ := near g h
    rw [l.inside h, roof_eq_ceiling_of_tau_ne_zero k, abs_of_nonneg (ceiling_nonneg (l.roofed.nonneg i) _)]
  · simpa only [add_comm _ (t _ _)] using Base.site_actual (Q' := fun i => 6 * M + big (R i) ^ c) (a.2 * log q) r f.eighth good (bt a.1) (bL.big.pow 2)
      (fun _ _ => mem_primes.1) (by bounded) fun _ _ => badPrimes_le
  · simpa only [flow_mem_near, add_comm _ (t _ _)] using near (i := i) (by simpa [good] using g) h

end GaussianTensorProducts.WeilInequalityCycles
