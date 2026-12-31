import GaussianModel.FormsAsCovers.FibrePowers.Comparison.Negligible
import GaussianModel.FormsAsCovers.FibrePowers.Comparison.ConstantExtension
import GaussianModel.FormsAsCovers.FibrePowers.Dimension.UpperBound
import GaussianModel.FormsAsCovers.FibrePowers.StableMultiplicities.Exponent

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open Grand.Variety (late)

variable {F Ω : Lin} [Tensor F] [Tensor Ω] {k₀ : SubField F} {k : SubField Ω} {σ : SitedFieldEmbedding F Ω} {φ₀ : Flow k₀} {φ : Flow k} {𝓣₀ : Smallness φ₀} {𝓣 : Smallness φ}
  {W₀ X M N V P : ℕ → Sys F} {W : ℕ → Sys Ω} {Λ L b u v ε η θ : ℝ} {r s : ℚ}

variable (σ 𝓣₀ 𝓣) in
structure IsCount (h : (ℕ → Sys F) → ℝ → ℝ) : Prop where
  reads {s : Set (ℕ → Sys F)} : s.Countable → ∃ (P : ℕ → Sys F) (κ : ℕ → ℝ), Systems k₀ late P ∧ 𝓣.Negligible late (famMap σ P) ∧ (∀ n, 0 < κ n) ∧
    ∀ N ∈ s, Systems k₀ late N → ∀ Λ ≥ 0, Tendsto (fun n => (P n * N n).hull k₀ (Λ * κ n) / κ n) late (𝓝 (h N Λ))
  le {N M : ℕ → Sys F} {Λ Λ' : ℝ} : 𝓣₀.LeUpToNegligible late N M → Systems k₀ late N → Systems k₀ late M → 0 ≤ Λ → Λ ≤ Λ' → h N Λ ≤ h M Λ'

variable [Complete F] [Complete Ω] (c : ∀ {ι : Type} [Finite ι] {A : F.Sub ι}, k₀ A → k (σ A)) (𝓢 : 𝓣.Stable late W)

variable (k₀ σ) in
structure Bounds (h : (ℕ → Sys F) → ℝ → ℝ) (ε : ℝ) (X : ℕ → Sys F) : Prop where
  whole {V : ℕ → Sys F} {Λ : ℝ} : Systems k₀ late V → 0 ≤ Λ → 𝓢.hull (famMap σ V) Λ ≤ h (X * V) Λ + 9 * ε * Λ
  sub {N V : ℕ → Sys F} {b L θ : ℝ} : Systems k₀ late V → IsPart k₀ late N V → Tendsto (fun n => (N n).rank / (V n).rank) late (𝓝 θ) → 0 ≤ b → 0 < L →
    𝓢.hull (famMap σ V) b ≤ θ * 𝓢.hull (famMap σ (X * N)) b + (8 * ε + h (X * V) L / L) * b + (1 + ε) * (h (X * V) L - θ * h (X * N) L)

include c

theorem IsCount.bounds {h} (count : IsCount σ 𝓣₀ 𝓣 h) (r₀ : k₀.Rich) (x : Systems k₀ late X) (m : Systems k₀ late M) (e0 : 0 < ε) (e1 : ε ≤ 1 / 4) (u0 : 0 < u)
    (v0 : 0 < v) (full : (1 - ε ^ 2) * u < h X u) (few : 𝓢.hull (famMap σ X) (2 / ε ^ 4 * u) < (1 + ε ^ 2) * u) (lo : (1 - ε ^ 2) * v < 𝓢.hull (famMap σ M) v)
    (hi : h (X * M) (2 * v) < h (X * M) v + ε ^ 4 * v) : Bounds k₀ σ 𝓢 h ε X := by
  have map {N} (x : Systems k₀ late N) : Systems k late (famMap σ N) := x.mono fun _ => over_emb c
  suffices ∀ {N V}, Systems k₀ late V → Systems k₀ late N → (∀ Λ ≥ 0, 𝓢.hull (famMap σ V) Λ ≤ h (X * V) Λ + 9 * ε * Λ) ∧ ∀ {b L θ}, IsPart k₀ late N V →
      Tendsto (fun n => (N n).rank / (V n).rank) late (𝓝 θ) → 0 ≤ b → 0 < L →
        𝓢.hull (famMap σ V) b ≤ θ * 𝓢.hull (famMap σ (X * N)) b + (8 * ε + h (X * V) L / L) * b + (1 + ε) * (h (X * V) L - θ * h (X * N) L) from
    ⟨fun y => (this y y).1 _, fun y s => (this y (s.systems y)).2 s⟩
  intro N V y z
  obtain ⟨P, κ, o, neg, p, a⟩ := count.reads (s := {X, X * M, X * V, X * N}) (by simp)
  obtain ⟨S, μ, over', -, q, base⟩ := 𝓢.bases ((show ({P * X, M, V, P * (X * N)} : Set _).Countable by simp).image (famMap σ))
  replace base N mem x Λ (l : 0 ≤ Λ) := (base _ ⟨N, mem, rfl⟩ (map x)).tendsto_hull l
  have drop {N Λ} (x : Systems k₀ late N) (l : 0 ≤ Λ) : 𝓢.hull (famMap σ (P * N)) Λ ≤ 𝓢.hull (famMap σ N) Λ := by rw [map_mul]; exact 𝓢.negligible_mul_le neg (map x) l
  have un n (y : ℝ) : μ n / κ n * (y * κ n) = y * μ n := by have := p n; field_simp
  have all : ∀ᶠ n in late, Commands k₀ (fun N => (sysMap σ N * S n).hull k) ε (μ n / κ n) (P n * X n) := by
    filter_upwards [o, x, m, (a X (by simp) x u u0.le).eventually_const_le full, (base M (by simp) m v v0.le).eventually_const_le lo,
      (base (P * X) (by simp) (o.mul x) _ (by positivity)).eventually_le_const ((drop x (by positivity)).trans_lt few),
      (a (X * M) (by simp) (x.mul m) (2 * v) (by positivity)).eventually_lt ((a (X * M) (by simp) (x.mul m) v v0.le).add_const _) hi] with n o x m full lo few hi
    simp only [mul_comm (S n), famMap_apply, Pi.mul_apply] at lo few
    refine (isReadingFunction_hull c r₀ 𝓢.rich (over' n).1).commands (o.mul x) m e0 e1 (div_pos (q n) (p n)) (mul_pos u0 (p n)) (mul_pos v0 (p n)) ?_ ?_ ?_ ?_
    · rwa [← mul_assoc, ← le_div_iff₀ (p n)]
    · rwa [un, ← mul_assoc, ← mul_assoc, ← div_le_iff₀ (q n)]
    · rw [un, ← mul_assoc]; exact fun b l => ((le_div_iff₀ (q n)).1 lo).trans (Sys.hull_mono (mul_pos v0 (q n)).le l)
    · rw [div_lt_iff₀ (p n), add_mul, div_mul_cancel₀ _ (p n).ne'] at hi; simpa only [Pi.mul_apply, mul_assoc] using hi.le
  refine ⟨fun Λ l => le_of_tendsto_of_tendsto (base V (by simp) y Λ l) ((a _ (by simp) (x.mul y) Λ l).add_const _) ?_, fun {b L θ} ⟨_, _, sub⟩ share b0 L0 => ?_⟩
  · filter_upwards [all, o, x, y] with n h o x y
    have := p n
    have le := h.hull_le c r₀ 𝓢.rich (over' n).1 (o.mul x) y e0.le (div_pos (q n) this).le (mul_nonneg l this.le)
    rw [un, mul_comm _ (S n)] at le
    exact (div_le_iff₀ (q n)).2 (le.trans_eq (by simp only [Pi.mul_apply, mul_assoc]; field_simp))
  have t := a _ (by simp) (x.mul y) L L0.le
  have := ge_of_tendsto' share fun n => div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)
  grw [← drop (x.mul z) b0]
  refine le_of_tendsto_of_tendsto (base V (by simp) y b b0) (((share.mul (base _ (by simp) (o.mul (x.mul z)) b b0)).add (((t.div_const L).const_add _).mul_const b)).add
    ((t.sub (share.mul (a _ (by simp) (x.mul z) L L0.le))).const_mul _)) ?_
  filter_upwards [all, o, x, y, sub] with n h o x y sub
  have := p n
  have le := h.hull_le_sub c r₀ 𝓢.rich (over' n).1 (o.mul x) y e0.le (div_pos (q n) this).le sub.1 (mul_nonneg b0 (q n).le) (mul_pos L0 this)
  simp only [mul_comm _ (S n)] at le
  exact (div_le_iff₀ (q n)).2 (le.trans_eq (by have := q n; simp only [famMap, MonoidHom.compLeft_apply, Function.comp, Pi.mul_apply, mul_assoc]; field))

variable (w : 𝓣₀.IsRuler late W₀) (same : ∀ t > 0, famMap σ (φ₀.along t W₀) = φ.along t W) {α : Type*} {l : Filter α} {h : α → (ℕ → Sys F) → ℝ → ℝ}
  (count : ∀ᶠ a in l, IsCount σ 𝓣₀ 𝓣 (h a)) (vol : ∀ t > (0 : ℚ), ∀ Λ > 0, Tendsto (h · (φ₀.along t W₀) Λ) l (𝓝 (min ((t : ℝ) ^ 𝓢.D) Λ)))
include w same

include count vol

end FormsAsCovers.Powers
