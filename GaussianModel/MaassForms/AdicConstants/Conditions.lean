import GaussianModel.MaassForms.AdicConstants.SmithNormalForm

noncomputable section
namespace Maass.Adic
open Filter Topology Matrix Set Module Real
open Fintype (card)

variable {σ : Scale} {E : Type} [NontriviallyNormedField E] {ι κ : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
  {α : σ → Type*} {P Q : Cond E ι} {Y Z : ∀ i, Submodule E (ι i → E)} {c : ℝ} {W : Type*} [SeminormedAddCommGroup W] [NormedSpace E W]

theorem uniformly {X : σ → Type*} [∀ i, Zero (X i)] {S p : ∀ i, X i → Prop} (z : ∀ i, S i 0)
    (h : ∀ x : ∀ i, X i, (∀ i, S i (x i)) → ∀ᶠ i in σ.𝒰, p i (x i)) : ∀ᶠ i in σ.𝒰, ∀ x, S i x → p i x := by
  have (i : σ) : ∃ x, S i x ∧ (p i x → ∀ y, S i y → p i y) := by have := z i; grind
  choose x s k using this
  exact (h x s).mono k

variable (σ E) in
theorem exists_scalar (C : ℝ) : ∃ D ≥ C, ∃ t : σ → E, ∀ i, ‖t i‖ = exp (D * σ.N i) := by
  obtain ⟨t, h⟩ := NormedField.exists_lt_norm E (exp C)
  have p := (exp_pos C).trans h
  exact ⟨log ‖t‖, (le_log_iff_exp_le p).2 h.le, (t ^ σ.N ·), fun i => by rw [mul_comm, exp_nat_mul, exp_log p, norm_pow]⟩

theorem Moderate.smul {x : ∀ i, α i → W} (h : Moderate x) {t : σ → E} {C} (l : ∀ᶠ i in σ.𝒰, ‖t i‖ ≤ exp (C * σ.N i)) : Moderate fun i => t i • x i :=
  h.mono C (l.mono fun i l r _ k u => by grw [Pi.smul_apply, norm_smul, l, k])

theorem Null.smul {x : ∀ i, α i → W} (h : Null x) {t : σ → E} {C} (l : ∀ᶠ i in σ.𝒰, ‖t i‖ ≤ exp (C * σ.N i)) : Null fun i => t i • x i :=
  h.mono C (l.mono fun i l r _ k u => by grw [Pi.smul_apply, norm_smul, l, k])

theorem moderate_iff {x : ∀ i, ι i → W} : Moderate x ↔ ∃ C, ∀ᶠ i in σ.𝒰, ‖x i‖ ≤ exp (C * σ.N i) := by
  simp only [Moderate, pi_norm_le_iff_of_nonneg (exp_nonneg _)]

theorem bounded_of_forall {a : ∀ i, Matrix (κ i) (ι i) E} (h : ∀ x, Moderate x → Moderate fun i => a i *ᵥ x i) : Bounded a := by
  choose x l k using fun i => exists_column (a i)
  exact (moderate_iff.1 (h x (.of_le_one l))).imp fun _ h => h.mono fun i h u v => (k i u v).trans h

theorem tendsto_ratio {d e : σ → ℕ} (l : d ≤ e) : Tendsto (fun i => (d i / e i : ℝ)) σ.𝒰 (𝓝 (limUnder (σ.𝒰 : Filter σ) fun i => (d i / e i : ℝ))) :=
  tendsto_nhds_limUnder <| ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (σ.𝒰.map _)
    (Eventually.of_forall (f := (σ.𝒰 : Filter σ)) fun i => ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.2 (l i)) (by simp)⟩)).imp fun _ h => h.2

theorem Within.mono (h : Within Y P) (l : ∀ x, Moderate x → P x → Q x) : Within Y Q := fun x m k => l x m (h x m k)

variable {a : ∀ i, Matrix (α i) (ι i) E}

theorem IsCond.congr (h : IsCond P) (e : ∀ x, Moderate x → (P x ↔ Q x)) : IsCond Q := h.imp fun _ h => ⟨h.1, fun x m => (e x m).symm.trans (h.2 x m)⟩

variable [IsUltrametricDist E]

theorem isCond_null_family [IsUltrametricDist W] (f : ∀ i, α i → (ι i → E) →ₗ[E] W)
    (h : ∀ x, Moderate x → Moderate fun i a => f i a (x i)) : IsCond fun x => Null fun i a => f i a (x i) := by
  classical
  let Λ i := {x : ι i → E | ‖x‖ ≤ exp (σ.N i * σ.N i) ∧ ∀ a, ‖f i a x‖ ≤ 1}
  have mem {x} (m : Moderate x) (l : ∀ᶠ i in σ.𝒰, ∀ a, ‖f i a (x i)‖ ≤ 1) : ∀ᶠ i in σ.𝒰, x i ∈ Λ i := by
    obtain ⟨C, m⟩ := moderate_iff.1 m
    filter_upwards [m, l, σ.tendsto_cast.eventually_ge_atTop C] with i m l k using ⟨by grw [m, k], l⟩
  have shrink {x} (m : Moderate x) : ∃ (D : ℝ) (t : σ → E), (∀ i, ‖t i‖ = exp (D * σ.N i)) ∧ ∀ᶠ i in σ.𝒰, (t i)⁻¹ • x i ∈ Λ i := by
    obtain ⟨C, k⟩ := h x m
    obtain ⟨D, l, t, e⟩ := exists_scalar σ E C
    refine ⟨D, t, e, mem (m.smul (C := -D) (by simp [e, exp_neg])) (k.mono fun i k a => ?_)⟩
    grw [map_smul, norm_smul, norm_inv, e, inv_mul_le_one₀ (exp_pos _), k, l]
  have span := uniformly (S := fun i (x : ι i → E) => ∀ u, ‖x u‖ ≤ 1) (p := fun i x => ∃ c ≠ (0 : E), c • x ∈ Λ i) (by simp) fun x l =>
    let ⟨_, t, e, m⟩ := shrink (.of_le_one l)
    m.mono fun i m => ⟨_, inv_ne_zero (norm_pos_iff.1 (e i ▸ exp_pos _)), m⟩
  obtain ⟨a, k⟩ := skolem.1 (span.mono fun i s => exists_basis (Λ := Λ i) (isBounded_iff_forall_norm_le.2 ⟨_, fun _ m => m.1⟩) fun u => by
    simpa [← Pi.single_smul] using s (Pi.single u 1) fun v => by rw [Pi.single_apply]; split <;> simp)
  have small {x : ∀ i, ι i → E} (m : ∀ᶠ i in σ.𝒰, x i ∈ Λ i) : ∀ᶠ i in σ.𝒰, ∀ u, ‖(a i *ᵥ x i) u‖ ≤ exp (1 * σ.N i) := by
    filter_upwards [m, k, (Scale.Poly.const (σ := σ) 2).le_exp one_pos] with i m ⟨_, _, _, k⟩ l u using (k _ m u).trans l
  refine ⟨a, bounded_of_forall fun x m => ?_, fun x m => ⟨fun n C => ?_, fun n => Null.mono n 0 (k.mono fun i ⟨e, m, s, _⟩ r p l b => ?_)⟩⟩
  · obtain ⟨D, t, e, m⟩ := shrink m
    exact ⟨D + 1, by simpa [mulVec_smul, e, inv_mul_le_iff₀, exp_pos, add_mul, exp_add] using small m⟩
  · obtain ⟨D, l, t, e⟩ := exists_scalar σ E (1 - C)
    have b : ∀ᶠ i in σ.𝒰, _ := .of_forall fun i => (e i).le
    filter_upwards [small (mem (m.smul b) (by simpa using n.smul b 0))] with i k u
    specialize k u; rw [mulVec_smul, Pi.smul_apply, norm_smul, e, ← le_div_iff₀' (exp_pos _), ← exp_sub, ← sub_mul] at k
    exact k.trans (by gcongr; linarith)
  rw [← s (x i), map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun u _ => by grw [map_smul, norm_smul, (m u).2, l]; simp

theorem isCond_kills (h : Bounded a) : IsCond (Kills a) :=
  isCond_null_family (W := E) (fun i (u : α i) => dotProductBilin E E (a i u)) fun _ => h.moderate

theorem isCond_true : IsCond (fun _ => True : Cond E ι) := ⟨fun _ => 0, .zero, by simp [Kills]⟩

theorem IsCond.and : IsCond P → IsCond Q → IsCond fun x => P x ∧ Q x
  | ⟨_, a, e⟩, ⟨_, b, e'⟩ => (isCond_kills (a.fromRows b)).congr fun x m => by rw [e x m, e' x m]; exact null_sum

theorem IsCond.all {γ : Type*} {s : Finset γ} {P : γ → Cond E ι} (h : ∀ j ∈ s, IsCond (P j)) : IsCond fun x => ∀ j ∈ s, P j x := by
  induction s using Finset.cons_induction with
  | empty => simpa using isCond_true
  | cons j s _ k => simp only [Finset.forall_mem_cons] at h ⊢; exact h.1.and (k h.2)

theorem IsCond.comp (h : IsCond P) {a : ∀ i, Matrix (ι i) (κ i) E} (b : Bounded a) : IsCond fun x => P fun i => a i *ᵥ x i :=
  let ⟨_, c, e⟩ := h
  (isCond_kills (c.mul b)).congr fun x m => by simp [e _ (b.moderate m), Kills]

theorem IsCond.add (h : IsCond P) {x y} (m : Moderate x) (m' : Moderate y) (p : P x) (p' : P y) : P fun i => x i + y i :=
  let ⟨_, _, e⟩ := h
  (e _ (m.add m')).2 (by simpa only [Kills, mulVec_add] using Null.add ((e x m).1 p) ((e y m').1 p'))

end Maass.Adic
