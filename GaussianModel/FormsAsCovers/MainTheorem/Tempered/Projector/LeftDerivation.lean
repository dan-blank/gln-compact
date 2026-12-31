import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.KernelWeights
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.EulerDerivative

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Matrix MeasureTheory
open Finset hiding mk
open Complex (I)
open scoped ContDiff

variable {n : ℕ} {x : Point n} {c d : ℤ} {A : FormOperator n} {T : ℝ → FormOperator n} {X : ℕ → ℝ → FormOperator n}

namespace BumpWithPhaseWeight

variable (φ : BumpWithPhaseWeight n)

theorem fderiv_eq {u : ℂ} (o : ‖u‖ = 1) (v w) : fderiv ℝ φ.1 (u • v) (u • w) = u ^ φ.w * fderiv ℝ φ.1 v w := by
  have d := φ.smooth.differentiable (by simp)
  simp only [← (d _).lineDeriv_eq_fderiv, lineDeriv, smul_comm _ u, ← smul_add, φ.spin u o, deriv_const_mul_field]

def der (e : Bool) (w : Flat n) : BumpWithPhaseWeight n := ⟨φ.1.der e w, φ.w - if e then -1 else 1, fun u o v => by
  have ne : u ≠ 0 := norm_ne_zero_iff.1 (o ▸ one_ne_zero)
  have : wirtingerDeriv e φ.1 (u • v) (u • w) = u ^ φ.w * wirtingerDeriv e φ.1 v w := by simp only [wirtingerDeriv, smul_comm I u, φ.fderiv_eq o, smul_eq_mul]; ring
  rw [zpow_sub₀ ne, div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero _ ne), mul_comm]
  refine .trans ?_ this
  rw [wirtinger_smul_right]; cases e <;> simp [Bump.der, Complex.inv_eq_conj o]⟩

def step (j : ℤ) (φ : BumpWithPhaseWeight n) : BumpWithPhaseWeight n :=
  ⟨⟨fun v => j * φ.1 v + φ.euler v, (contDiff_const.mul φ.smooth).add φ.euler.smooth, φ.compact.mul_left.add φ.euler.compact⟩, φ.w, fun u o v => by
    simp only [Bump.euler, φ.spin u o, φ.fderiv_eq o]; ring⟩

def tower (j : ℤ) (i : ℕ) (R : ℝ) : FormOperator n := (R : ℂ) ^ j • mollify ((step j)^[i] φ).1 R

end BumpWithPhaseWeight

inductive Tower (c : ℤ) : (ℕ → ℝ → FormOperator n) → Prop
  | mono {j : ℤ} (φ : BumpWithPhaseWeight n) {A : FormOperator n} : j ≤ c → A ∈ ops n → Tower c fun i R => φ.tower j i R * A
  | zero : Tower c 0
  | add {X Y : ℕ → ℝ → FormOperator n} : Tower c X → Tower c Y → Tower c (X + Y)

def HasTower (c : ℤ) (T : ℝ → FormOperator n) : Prop := ∃ X, Tower c X ∧ ∀ R > 0, ∀ W, ∀ x ∈ dom n, T R W x ∅ = X 0 R W x ∅

theorem HasTower.add {U} (a : HasTower c T) (b : HasTower c U) : HasTower c fun R => T R + U R :=
  let ⟨_, s, e⟩ := a; let ⟨_, t, f⟩ := b; ⟨_, s.add t, fun R p W x m => congr($(e R p W x m) + $(f R p W x m))⟩

theorem hasTower_fil (f : Fil d A) (φ : BumpWithPhaseWeight n) (j : ℤ) (l : j - d ≤ c) : HasTower c fun R => (R : ℂ) ^ j • (mollify φ.1 R * A) := by
  induction f generalizing φ j with
  | base _ b => exact ⟨_, .mono (j := j) φ (by omega) b, fun _ _ _ _ _ => rfl⟩
  | raise r _ _ p =>
    cases r with
    | flat e v =>
      refine (p ⟨⟨_, (φ.der e v).smooth.neg, (φ.der e v).compact.neg⟩, _, (φ.der e v).spin.neg⟩ (j - 1) (by omega)).imp fun _ => .imp_right fun h R o W x m => .trans ?_ (h R o W x m)
      have ne : (R : ℂ) ≠ 0 := mod_cast o.ne'
      have this (W) : mollify ⟨_, (φ.der e v).smooth.neg, (φ.der e v).compact.neg⟩ R W x = (R : ℂ) • mollify φ.1 R (flatDeriv e v W) x :=
        .trans (by simp [mollify_apply _ _ _ m, integral_neg, BumpWithPhaseWeight.der]) congr($(mollify_mul_flatDeriv φ.1 R e v) W x).symm
      simp [this, zpow_sub_one₀ ne, mul_assoc, ne]
    | cov e _ =>
      refine ⟨_, .zero, fun R _ W x m => mul_eq_zero_of_right _ ?_⟩
      refine (congrFun (mollify_apply φ.1 R _ m) ∅).trans ?_
      refine .trans ((ContinuousLinearMap.proj (R := ℂ) ∅).integral_comp_comm (φ.integrable (contDiff_along _ _ m).continuous)).symm ?_
      simp [wedgeOp_apply, ExteriorFockSpace.wedge_apply]
  | zero => exact ⟨_, .zero, by simp⟩
  | add _ _ p q => simpa only [mul_add, smul_add] using (p φ j l).add (q φ j l)

theorem IsHomogeneousSmoothing.hasTower (s : IsHomogeneousSmoothing c T) : HasTower c T := by
  induction s with
  | mono j φ b => exact hasTower_fil (b.fil (.base le_rfl (one_mem _))) φ j (by omega)
  | zero => exact ⟨_, .zero, by simp⟩
  | add _ _ a b => exact a.add b

theorem IsHomogeneousSmoothing.soft (s : IsHomogeneousSmoothing c T) : Soft c T := s.rec (fun j φ _ b => .mono j φ.1 b) .zero fun _ _ => .add

end FormsAsCovers.Summit.Tempered.Leaf
