import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.Calculus

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v

section
variable {𝕀 : Type} {𝓕 : Filter 𝕀} {W : 𝕀 → Type} [∀ i, Fintype (W i)] {Lg : 𝕀 → ℝ}
abbrev Wt (𝓕 : Filter 𝕀) (Lg : 𝕀 → ℝ) (Γ : 𝕀 → Type) [∀ i, Fintype (Γ i)] (c : ℝ) : Prop :=
  Tendsto (fun i => Real.log (card (Γ i)) / Lg i) 𝓕 (𝓝 c)
abbrev NearlyUniformInLimit (𝓕 : Filter 𝕀) {Γ : 𝕀 → Type} [∀ i, Fintype (Γ i)] (f : ∀ i, W i → Γ i) : Prop := ∀ ε > 0, ∀ᶠ i in 𝓕, IsNearUniform ε (f i)
variable {Γ Γ' : 𝕀 → Type} [∀ i, Fintype (Γ i)] [∀ i, Fintype (Γ' i)] {c c' : ℝ}
theorem Wt.prod [∀ i, Nonempty (Γ i)] [∀ i, Nonempty (Γ' i)] (h : Wt 𝓕 Lg Γ c) (h' : Wt 𝓕 Lg Γ' c') :
    Wt 𝓕 Lg (fun i => Γ i × Γ' i) (c + c') := (Tendsto.add h h').congr fun i => by
  rw [card_prod, Nat.cast_mul, Real.log_mul (by exact_mod_cast card_ne_zero) (by exact_mod_cast card_ne_zero), add_div]
theorem Wt.pi {ι : Type} [Fintype ι] [DecidableEq ι] {Δ : ι → 𝕀 → Type} [∀ k i, Fintype (Δ k i)] [∀ k i, Nonempty (Δ k i)]
    {c : ι → ℝ} (h : ∀ k, Wt 𝓕 Lg (Δ k) (c k)) : Wt 𝓕 Lg (fun i => ∀ k, Δ k i) (∑ k, c k) :=
  (tendsto_finset_sum _ fun k _ => h k).congr fun i => by
    rw [card_pi, Nat.cast_prod, Real.log_prod fun _ _ => by exact_mod_cast card_ne_zero, Finset.sum_div]
theorem HasFewClasses.ker (hL : Tendsto Lg 𝓕 atTop) (h : Wt 𝓕 Lg Γ c) (f : ∀ i, W i → Γ i) : HasFewClasses 𝓕 Lg fun i => Setoid.ker (f i) :=
  ⟨c + 1, ((h.eventually_lt_const (lt_add_one c)).and (hL.eventually_gt_atTop 0)).mono fun i a =>
    ⟨_, ((div_lt_iff₀ a.2).1 a.1).le, det_top _⟩⟩
omit [∀ i, Fintype (W i)] in
theorem HasFewClasses.mono {y y' : ∀ i, Setoid (W i)} (h : HasFewClasses 𝓕 Lg y) (l : ∀ᶠ i in 𝓕, y i ≤ y' i) : HasFewClasses 𝓕 Lg y' :=
  h.imp fun _ h => (h.and l).mono fun _ ⟨⟨m, a, b⟩, d⟩ => ⟨m, a, b.mono_right d⟩
omit [∀ i, Fintype (W i)] in
theorem HasFewClasses.inf {y y' : ∀ i, Setoid (W i)} (h : HasFewClasses 𝓕 Lg y) (h' : HasFewClasses 𝓕 Lg y') : HasFewClasses 𝓕 Lg fun i => y i ⊓ y' i := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  refine ⟨C + C', (h.and h').mono fun i ⟨⟨m, a, b⟩, m', a', b'⟩ => ⟨m * m', ?_, b.inf b'⟩⟩
  have := Real.log_natCast_nonneg m
  have := Real.log_natCast_nonneg m'
  rcases eq_or_ne (m * m') 0 with e | e
  · rw [e]; simp only [Nat.cast_zero, Real.log_zero]; linarith
  · rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast left_ne_zero_of_mul e) (by exact_mod_cast right_ne_zero_of_mul e)]
    linarith

def optionFinValueType (J : ℕ) (A B : Type) : Option (Fin J) → Type
  | none => A
  | some _ => B
instance (J : ℕ) (A B : Type) [a : Fintype A] [b : Fintype B] : ∀ o, Fintype (optionFinValueType J A B o)
  | none => a
  | some _ => b
def oF {J : ℕ} {A B : Type} (p : A × (Fin J → B)) : ∀ o, optionFinValueType J A B o
  | none => p.1
  | some a => p.2 a
theorem oF_bij {J : ℕ} {A B : Type} : Function.Bijective (oF (J := J) (A := A) (B := B)) :=
  ⟨fun _ _ e => Prod.ext (congrFun e none) (funext fun a => congrFun e (some a)),
    fun x => ⟨(x none, fun a => x (some a)), funext fun o => by cases o <;> rfl⟩⟩

namespace PtSys
variable {Y : Type} [MetricSpace Y] [Hadamard Y] [HCone Y] {pt : (∀ i, Setoid (W i)) → Y} (P : PtSys 𝓕 Lg pt)
include P
theorem congr {y y'} (hs : HasFewClasses 𝓕 Lg y) (h : ∀ᶠ i in 𝓕, y i = y' i) : pt y = pt y' :=
  P.det y y' (fun _ => 1) hs (by simpa using tendsto_const_nhds) (h.mono fun _ e => ⟨.of_le e.le, .of_le e.ge⟩)
theorem flat' {ι : Type} [Fintype ι] [DecidableEq ι] {Δ : ι → 𝕀 → Type} [∀ k i, Fintype (Δ k i)] (f : ∀ k i, W i → Δ k i)
    (c : ι → ℝ) (hf : NearlyUniformInLimit 𝓕 fun i ω k => f k i ω) (hc : ∀ k, Wt 𝓕 Lg (Δ k) (c k)) :
    ∃ Ψ : (ι → ℝ≥0) → Y, Ψ 0 = 0 ∧ (∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) ∧ (∀ (t : ℝ≥0) a, Ψ (t • a) = t • Ψ a) ∧
      (∀ a b, dist (Ψ a) (Ψ b) ^ 2 = ∑ k, c k * ((a k : ℝ) - b k) ^ 2) ∧
      (∀ a b, ip (Ψ a) (Ψ b) = ∑ k, c k * (a k * b k)) ∧
      (∀ (x : ℕ → ι → ℝ≥0) n, boxSum (fun a => Ψ (x a)) n = Ψ (∑ a ∈ Finset.range n, x a)) ∧
      ∀ (J : Set ι) y, (∀ i ω ω', y i ω ω' ↔ ∀ k ∈ J, f k i ω = f k i ω') → pt y = Ψ (J.indicator 1) := by
  obtain ⟨Ψ, add, smul, dst, ind⟩ := P.flat f c (fun ε hε => (hf ε hε).mono fun _ a => a.ins) hc
  have zero : Ψ 0 = 0 := by simpa using smul 0 0
  refine ⟨Ψ, zero, add, smul, dst, fun a b => ?_, fun x n => ?_, fun J y h => ?_⟩
  · rw [ip, nrm, nrm, ← zero, dst, dst, dst, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.zero_apply, NNReal.coe_zero]; ring
  · induction n with
    | zero => simp [boxSum, zero]
    | succ n ih => rw [boxSum, ih, Finset.sum_range_succ, add]
  · rw [ind]
    refine congrArg pt (funext fun i => Setoid.ext fun ω ω' => (h i ω ω').trans ?_)
    exact ⟨fun e => funext fun k => e k k.2, fun e k hk => congrFun e ⟨k, hk⟩⟩
variable [∀ i, Nonempty (W i)]
theorem star {J : ℕ} (f : ∀ i, W i → Γ i) (g : Fin J → ∀ i, W i → Γ' i) (h : NearlyUniformInLimit 𝓕 fun i ω => (f i ω, fun a => g a i ω))
    (hc : Wt 𝓕 Lg Γ c) (hc' : Wt 𝓕 Lg Γ' c') : ∃ Ψ : (Option (Fin J) → ℝ≥0) → Y, (∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) ∧
      (∀ a b, ip (Ψ a) (Ψ b) = c * (a none * b none) + ∑ k, c' * (a (some k) * b (some k))) ∧
      (∀ (x : ℕ → Option (Fin J) → ℝ≥0) n, boxSum (fun a => Ψ (x a)) n = Ψ (∑ a ∈ Finset.range n, x a)) ∧
      pt (fun i => Setoid.ker (f i)) = Ψ (Pi.single none 1) ∧
      ∀ a, pt (fun i => Setoid.ker (g a i)) = Ψ (Pi.single (some a) 1) ∧
        pt (fun i => Setoid.ker fun ω => (f i ω, g a i ω)) = Ψ (Pi.single none 1 + Pi.single (some a) 1) := by
  have hw : ∀ o, Wt 𝓕 Lg (fun i => optionFinValueType J (Γ i) (Γ' i) o) (o.elim c fun _ => c') := fun o => by
    cases o
    exacts [hc, hc']
  obtain ⟨Ψ, -, add, -, -, hip, bs, ind⟩ := P.flat' (Δ := fun o i => optionFinValueType J (Γ i) (Γ' i) o)
    (fun o i ω => oF (f i ω, fun a => g a i ω) o) _ (fun ε hε => (h ε hε).mono fun i a => (a.comp_bij (g := oF) oF_bij).ins) hw
  refine ⟨Ψ, add, fun a b => ?_, bs, (ind {none} _ fun i ω ω' => ?_).trans (congrArg Ψ ?_),
    fun a => ⟨(ind {some a} _ fun i ω ω' => ?_).trans (congrArg Ψ ?_),
      (ind {none, some a} _ fun i ω ω' => ?_).trans (congrArg Ψ ?_)⟩⟩
  · simp only [hip, Fintype.sum_option, Option.elim]
  · exact ⟨fun e k hk => by cases hk; exact e, fun e => e none rfl⟩
  · funext o; cases o <;> simp
  · exact ⟨fun e k hk => by cases hk; exact e, fun e => e (some a) rfl⟩
  · funext o; cases o <;> simp [Set.indicator, Pi.single_apply]
  · refine ⟨fun e k hk => ?_, fun e => Prod.ext (e none (.inl rfl)) (e (some a) (.inr rfl))⟩
    rcases hk with rfl | rfl
    exacts [(Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2]
  · funext o; cases o <;> simp [Set.indicator, Pi.single_apply]
end PtSys
end

namespace Setup
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] (S : Setup R Kd)
theorem M_pos (j k) : 0 < S.M j k := Nat.pos_of_dvd_of_pos (S.M_ge j k).2 (NeZero.pos _)
instance (j) : Nonempty (S.Ω j) := ⟨(0, fun c => ⟨0, S.M_pos j c.1⟩)⟩
instance (i) : Nonempty (S.RowsResiduesBoxes i) := ⟨(0, Classical.arbitrary _)⟩
abbrev W (Γ : S.LevelPrimeIndex → Type) [∀ i, Fintype (Γ i)] (c : ℝ) : Prop := Wt S.F (fun i => S.LevelLogScale i.1) Γ c
variable {S}
def act (k : ∀ j, S.G j) (h : S.IntegralAffineSequences) (i : S.LevelPrimeIndex) (w : S.RowsResiduesBoxes i) : S.RowsResiduesBoxes i :=
  ((Aff.map (Int.castRingHom _) (h i.1).1).app w.1 (w.2.ξ _), w.2.mv (k i.1).1)
theorem act_mul (k k' h h') (i : S.LevelPrimeIndex) (w) : act (k * k') (h * h') i w = act k h i (act k' h' i w) :=
  Prod.ext (by
    change (Aff.map _ ((h i.1).1 * (h' i.1).1)).app _ _ = (Aff.map _ (h i.1).1).app ((Aff.map _ (h' i.1).1).app w.1 (w.2.ξ _)) (w.2.ξ _)
    rw [map_mul]
    simp [Aff.app, Matrix.add_mulVec, Matrix.mulVec_add, add_assoc]) (ResiduesAndBoxes.mv_mul _ _ _)
end Setup

end HeightLimitLattices
