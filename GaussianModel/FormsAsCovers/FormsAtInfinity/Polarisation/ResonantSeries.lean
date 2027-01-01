import GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.NaturalFrameTails

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Filter Topology
open Newton (Forms right rightAt rightF size d₁ d₂ tw idx onLeaf IsDegree)
open Norm (Fibre Atlas Size by₁)
open Tail (per Tails Closes)
open scoped Matrix MatrixGroups

variable {n k q : ℕ} {I : Type}

theorem words_of_word {w : I → ExteriorFockSpace (Idx n)} {l b : I → ℝ} {x : I → Point n} (b0 : ∀ i, 0 ≤ b i) (h : ∀ L, ∃ C, ∀ i, ‖Tail.word (l i) (x i) L (w i)‖ ≤ C * b i)
    (inv : ∀ i u, per false (l i) (x i) (inFrame (l i) (x i) u) = u) (d) : ∀ᶠ C in atTop, ∀ i, Words (vectors (inFrame (l i) (x i)) 1) d (w i) (C * b i) := by
  induction d generalizing w with
  | zero => exact let ⟨C, h⟩ := h []; (eventually_ge_atTop C).mono fun _ le i => (h i).trans (mul_le_mul_of_nonneg_right le (b0 i))
  | succ d ih =>
    obtain ⟨C, C0, all⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun q : Bool × Period n =>
      @ih (fun i => hook q.1 (per false (l i) (x i) (Pi.single q.2 1)) (w i)) fun L => by simpa only [hook_apply] using! h ((q.1, Pi.single q.2 1) :: L))).exists
    filter_upwards [eventually_ge_atTop (Fintype.card (Period n) * C)] with D le i q m
    convert (Words.sum .univ fun a => ((all (q.1, a) i).smul (tw q.1 (inFrame (l i) (x i) q.2 a))).mono le_rfl (mul_le_of_le_one_left (mul_nonneg C0 (b0 i))
      (le_of_eq_of_le (by cases q.1 <;> simp [tw]) ((norm_le_pi_norm _ a).trans m)))).mono le_rfl ((mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right le (b0 i))) using 1
    conv_lhs => rw [← inv i q.2, pi_eq_sum_univ' (inFrame _ _ q.2), map_sum]
    simp only [← hook_smul, map_smul]; simp only [hook_apply, Finset.sum_apply, map_sum, Finset.sum_smul]; exact Finset.sum_comm

def Reduces (Γ : Subgroup SL(n, ℂ)) (ht : SL(n, ℂ) → ℝ) (a : ℕ) : Prop :=
  ∃ C, ∀ g, ∃ γ ∈ Γ, ∃ R ≥ 2, (∀ i k, ‖(g * γ).1 i k‖ ≤ R) ∧ (∀ i k, ‖(g * γ).1⁻¹ i k‖ ≤ R) ∧ ht (g * γ) * R ^ a ≤ C

variable {P : Type} [Grand.Limit.Divisors P] {Y : Tests.Space P} {F : Fibre Y} {A : Atlas (k + 2) F} {L : Labels (k + 2) P} {N : ℕ} {κ : L.Cell} {y₀ u : ℝ}

omit [Grand.Limit.Divisors P] in
theorem limit_of_steps {A : Atlas n F} {Z m η} {w : ℕ → Point n → Norm.Jet n} {C θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (each : ∀ j, A.Limit Z m (w j))
    (h : ∀ x ∈ A.points Z, Tendsto (w · x) atTop (𝓝 (η x)) ∧ ∀ j, A.JetLE x m (w (j + 1) x - w j x) (C * θ ^ j)) : A.Limit Z m η := by
  refine Atlas.limit_of_near fun ε ε0 => ?_
  obtain ⟨j, small⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).const_mul (C / (1 - θ))).eventually_lt_const (u := ε) (by simpa)).exists
  refine ⟨_, each j, fun x z => ?_⟩
  obtain ⟨lim, step⟩ := h x z
  have C0 : 0 ≤ C := by simpa using (step 0).val.nonneg
  have p := sub_pos.2 hθ.2; have θ0 := hθ.1
  have sum (i) : A.JetLE x m (w (i + j) x - w j x) (C / (1 - θ) * (θ ^ j - θ ^ (i + j))) := by
    induction i with
    | zero => simpa using Atlas.jetLE_zero
    | succ i ih => exact (ih.add (step (i + j))).congr (by rw [add_right_comm i]; abel) (le_of_eq (by field_simp; ring))
  have sum (i) := (sum i).congr rfl (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
  have t := (lim.comp (tendsto_add_atTop_nat j)).sub_const (w j x)
  exact ⟨size_limit t.fst_nhds (sum · |>.1) small, size_limit t.snd_nhds.fst_nhds (sum · |>.2) small,
    size_limit t.snd_nhds.snd_nhds.fst_nhds (sum · |>.3) small, size_limit t.snd_nhds.snd_nhds.snd_nhds (sum · |>.4) small⟩

end FormsAsCovers.Infinity.Polar
