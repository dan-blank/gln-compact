module

public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Curve
public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
open HCone

variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}

theorem pow_add_pow_le {l : ℝ} (hl : 2 ≤ l) (a b : ℕ) : l ^ a + l ^ b ≤ l ^ (a + b + 1) := by
  have h₁ : l ^ a ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₂ : l ^ b ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₃ : 0 ≤ l ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem sum_le_mul {k : ℕ} {f : Fin k → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) : ∑ v, f v ≤ k * c := by
  simpa using Finset.sum_le_card_nsmul Finset.univ f c fun v _ => h v

theorem dist_redF_ctr_le (P : Nat.Primes) (y : A.M.F) (a : (A.res P).M.F) :
    dist (A.reduceFiltration P y.ctr) a ≤ |y.mean| + dist (A.reduceFiltration P y) a :=
  (dist_triangle _ _ _).trans (add_le_add_left ((lipschitz_dist_reduction_le P _ _).trans_eq (dist_center_self₂ (L := A.M.Sub Unit) A.mass y)) _)

theorem abs_nrm_sub_red {P : Nat.Primes} {lam η : ℝ} (S : Site (p := P) (A.res P) n lam η) (y : A.M.F)
    (x : S.W.M.F) : |nrm y - nrm x| ≤ dist (A.reduceFiltration P y) (S.inc x) := by
  rw [← (mean_reduction_and_norm_reduction P y).2, ← (S.inc_mean x).2]
  exact abs_nrm_sub_le _ _

theorem isRat_fib (hA : HeightLaws d C) {k R Q : ℕ} {z : Fin k → A.M.F} (hf hz) (hQ : 1 ≤ Q) (hm : ∀ v, |(z v).mean| ≤ 2) :
    let h := (zData z R hf hz).fib (qq (Q, 1))
    |h.mean| ≤ 2 * k ∧ IsRat d h.ctr (k * R + 2 * k) (d.D h) := by
  intro h
  have off := off_rat (zData z R hf hz) (fun _ => rfl) hQ
  have e : (zData z R hf hz).hn.fib (qq (Q, 1)) = h := HarderNarasimhan.Data.hnCurve_fiber_of_off _ off
  have mean : |h.mean| ≤ 2 * k := by
    rw [← e, HarderNarasimhan.Data.mean_fib _ off.1]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_mul hm).trans_eq (mul_comm _ _))
  have RR : (zData z R hf hz).RR = k * R := by simp [HarderNarasimhan.Data.RR, zData, nodeData]
  have range : InRange h (k * R) := by
    have := (mesh_iff_intLab.2 ((zData z R hf hz).intLab_fib off.1)).2
    rwa [e, RR, Nat.cast_mul] at this
  exact ⟨mean, (IsRat.ctr hA (Arith.fin_fib _ hf _) range).mono (by linarith) le_rfl⟩

structure Setup (d : Degree A) {s : Sc} (𝒮 : Fam A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : NameSampleSpace → ℤ
  Y : NameSampleSpace → ℤ
  locX : Loc X
  locY : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  rat₁ : IsRat d y₁ (s.t + 1) D₁
  rat₂ : IsRat d y₂ (s.t + 1) D₂
  lift₁ : IsLift 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.TowerInterpolant j α) X
  lift₂ : IsLift 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → Ren
  E₁ : ∀ p : PrimeWindow₂ C₀ s.J, NameSampleSpace → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : PrimeWindow₂ C₀ s.J, NameSampleSpace → ZMod ((p.1 : ℕ) ^ n)
  unif : ∀ p, Unif (pair (E₁ p) (E₂ p))
  hat : ∀ p v, Hat s (ln (E₁ p) (E₂ p) (node k v)) (variableMap₂ (g v) X) ∧ Hat s (E₂ p) (variableMap₂ (g v) Y)

abbrev Setup.x {s : Sc} {𝒮 : Fam A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : Setup d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : PrimeWindow₂ C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := lab (𝒮 p).T j α (ln (U.E₁ p) (U.E₂ p) (node k v)) (U.E₂ p)

variable (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀

end AbcFoundations.JetTheory.Double
