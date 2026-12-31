import GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.TameFamilies
import GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.ClosedLimit
import GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.CartanFormula

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset Filter Topology
open Capelli (Mat Q extend leafForms eigen Slides)
open Thom (Bdd)
open scoped MatrixGroups

variable {n N k d : ℕ} {ι : Type} {ht : Mat n → ℝ} {μ : Bool → Fin n → ℂ} {V : Forms n} {b : ℂ} {L : Set ℂ}

structure Ready (ht : Mat n → ℝ) (k : ℕ) (W : ι → Forms n) : Prop where
  tame : W ∈ tame (fun x => ht x.1) ι
  d₁ : each ι d₁ W ∈ higher (Newton.tame (fun x => ht x.1) ι) k
  d₂ : each ι d₂ W ∈ higher (Newton.tame (fun x => ht x.1) ι) k

def seed (μ : Bool → Fin n → ℂ) (k : ℕ) (b : ℂ) : FormOperator n := Q μ k * extend b

structure IsInput (ht : Mat n → ℝ) (μ : Bool → Fin n → ℂ) (d : ℕ) (V : Forms n) : Prop where
  leaf : V ∈ leafForms n d
  eigen : V ∈ eigen μ
  within : ∃ r, V ∈ within n r
  bdd : Bdd (dom n) (fun γ : SL(n, ℂ) => ht fun i j => γ i j) fun γ => ⇑(right γ V)

lemma right_seed (γ : SL(n, ℂ)) (μ k b) : Commute (right γ) (seed μ k b) :=
  (right_ops γ (Capelli.Q_mem μ k)).mul_right (Capelli.right_extend γ b)

namespace IsInput

variable (v : IsInput ht μ d V)
include v

theorem seed_leaf (k) (z : b ≠ 0) : seed μ k b V ∈ leafForms n d :=
  Capelli.Q_leaf μ k d (extend b V) ⟨(Capelli.extend_slides z v.leaf.1).leaf, Capelli.extend_degree v.leaf.2⟩

variable [NeZero n] (m : IsModerate N ht) (c : IsCompact L) (z : ∀ b ∈ L, b ≠ 0)
include m c z

theorem ready (k) : Ready ht k fun b : L => seed μ k b V := by
  obtain ⟨r, w⟩ := v.within
  have t := m.tame (W := fun b : L => extend b V) (fun b => extend_within w (z b b.2))
    ((Capelli.bdd_extend (W := fun a : L × SL(n, ℂ) => right a.2 V) (v.bdd.reindex Prod.snd) c z fun a => a.1.2).congr
      fun a x _ => congr($((Capelli.right_extend a.2 a.1).eq) V x))
  have o := Capelli.Q_source (fun _ b _ w => tame_op w b) t (fun b => Capelli.extend_slides (z b b.2) v.leaf.1)
    (fun b => Capelli.eigen_special (Capelli.extend_special (z b b.2)) v.eigen) k
  exact ⟨tame_op t (Capelli.Q_mem μ k), o.1, o.2⟩

end IsInput

def contractAt (x : Point n) (a : Bool × Period n) : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n) :=
  ∑ c, tw a.1 (dualFrame a.2 c x) • contract (idx a.1 c)

def coeffAt (x : Point n) (l : Fin d → Bool × Period n) : ExteriorFockSpace (Idx n) →L[ℂ] ℂ :=
  .proj ∅ ∘L ((List.ofFn l).map (contractAt x)).prod

def probe (κ : ℕ) (l : Fin d → Bool × Period n) : FormOperator n :=
  mul ((1 + ∑ i, (βC i).bar true * βC i) ^ κ) * ((List.ofFn l).map fun a => contractOp a.1 (dualFrame a.2)).prod

lemma probe_mem_ops (κ) (l : Fin d → Bool × Period n) : probe κ l ∈ ops n :=
  mul_mem (mul_mem_ops (pow_mem (add_mem (one_mem _) (sum_mem fun i _ => mul_mem (bar_mem _ (βC_mem i)) (βC_mem i))) κ))
    (list_prod_mem (List.forall_mem_map.2 fun _ _ => (IsGen.contract _ _).mem))

lemma norm_weighted_coeff_eq (κ) (l : Fin d → Bool × Period n) (W : Forms n) (x) :
    ‖probe κ l W x ∅‖ = (1 + ∑ i, ‖βC i x‖ ^ 2) ^ κ * ‖coeffAt x l (W x)‖ := by
  have e (l : List (Bool × Period n)) :
      (l.map fun a => contractOp a.1 (dualFrame a.2)).prod W x = (l.map (contractAt x)).prod (W x) := by
    induction l with
    | nil => rfl
    | cons a l i => simp [contractOp_apply, i, contractAt]
  have c : (1 + ∑ i, (βC i).bar true * βC i : Coef n) x = (1 + ∑ i, ‖βC i x‖ ^ 2 : ℝ) := by simp [Complex.conj_mul']
  rw [probe, Module.End.mul_apply, mul_apply, e, Coef.pow_apply, c, Pi.smul_apply, norm_smul, norm_pow,
    Complex.norm_of_nonneg (by positivity)]
  rfl

def Decays (ht : Mat n → ℝ) (d κ : ℕ) (F : ι → Point n → ExteriorFockSpace (Idx n)) : Prop :=
  ∀ (l : Fin d → Bool × Period n) (M : ℝ), ∃ C : ℝ, ∀ i, ∀ x ∈ dom n, size x ≤ M →
    (1 + ∑ j, ‖βC j x‖ ^ 2) ^ κ * ‖coeffAt x l (F i x)‖ ≤ C * ht x.1

variable {U : ℕ → Forms n} {F : Point n → ExteriorFockSpace (Idx n)} (t : ∀ x, Tendsto (fun j => U j x) atTop (𝓝 (F x)))
include t

lemma limit_eq {E : Type} [NormedAddCommGroup E] (f g : ExteriorFockSpace (Idx n) → E) {x y} (h : ∀ j, f (U j x) = g (U j y))
    (c : Continuous f := by fun_prop) (d : Continuous g := by fun_prop) : f (F x) = g (F y) :=
  tendsto_nhds_unique (((c.tendsto _).comp (t x)).congr h) ((d.tendsto _).comp (t y))

lemma limit_leaf (h : ∀ j, U j ∈ leafForms n d) : IsLeafForm F ∧ ∀ x, HasDegree d (F x) :=
  ⟨⟨fun c d e a b x s => limit_eq t (fun w => _ * w s) (· s) fun j => (h j).1.invariant c d e a b x s,
    fun x => limit_eq t (y := x) (fun w => ∑ a, euler x a • contract (.inl a) w) (fun _ => 0) fun j => (h j).1.hol x,
    fun x => limit_eq t (y := x) (fun w => ∑ a, star (euler x a) • contract (.inr a) w) (fun _ => 0) fun j => (h j).1.anti x⟩,
    fun x s e => limit_eq t (y := x) (· s) (fun _ => 0) fun j => (h j).2 x s e⟩

end FormsAsCovers.Infinity.Newton
