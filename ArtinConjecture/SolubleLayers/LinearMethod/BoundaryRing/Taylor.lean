import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.UniquenessSets
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Characters
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Laurent
open Filter Topology
noncomputable section
namespace ArtinSoluble.L
variable {p : ℕ} [hp : Fact p.Prime] {ι σ G C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [NormedField C]
  {f : Chars G C → C} {r ε M : ℝ} {χ ψ : Chars G C}
open Chars Laurent

theorem TorusBasis.of_equiv [Finite σ] [DecidableEq σ] (e : G ≃ₜ* Multiplicative (σ → ℤ_[p])) :
    TorusBasis p fun i => e.symm (.ofAdd (Pi.single i 1)) := by
  refine ⟨.of_hom (e : G →ₜ* Multiplicative (σ → ℤ_[p])) fun _ => e.apply_symm_apply _, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := e.symm.surjective x
  exact IsFiniteZpModule.apply_mem (e.symm : Multiplicative (σ → ℤ_[p]) →ₜ* G)
    (Subgroup.closure (Set.range fun i => e.symm (.ofAdd (Pi.single i 1)))).topologicalClosure isClosed_closure
    (fun i => subset_closure (Subgroup.subset_closure ⟨i, rfl⟩)) y

variable (G) in
theorem exists_torusBasis [IsMulTorsionFree G] : ∃ (n : ℕ) (g : Fin n → G), TorusBasis p g :=
  let ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) G
  ⟨n, _, .of_equiv e⟩

theorem Chars.hol_mon [Fintype σ] (g : σ → G) (m : σ → ℕ) : Hol (mon (C := C) g m) :=
  Hol.prod .univ (f := fun i (χ : Chars G C) => ((χ (g i) : C) - 1) ^ m i) fun i _ => ((Hol.apply (C := C) (g i)).sub (.const 1)).pow (m i)

theorem Chars.mon_add [Fintype σ] (g : σ → G) (m n : σ → ℕ) : mon g (m + n) χ = mon g m χ * mon g n χ := by
  simp [mon, pow_add, Finset.prod_mul_distrib]

theorem Chars.norm_mon_le [Fintype σ] (g : σ → G) (m : σ → ℕ) (h : χ ∈ ball C .univ r) : ‖mon g m χ‖ ≤ r ^ ∑ i, m i := by
  simp only [mon, norm_prod, norm_pow, ← Finset.prod_pow_eq_pow_sum]
  gcongr
  exact h _ trivial

variable (C) in
def Chars.mons [Fintype σ] (g : σ → G) : Submonoid (Chars G C → C) where
  carrier := .range (mon g)
  one_mem' := ⟨0, by ext; simp [mon]⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, funext fun _ => mon_add g a b⟩

namespace TorusBasis
variable [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] {g : σ → G} (hg : TorusBasis p g)
include hg

theorem mem_ball (h0 : 0 ≤ r) {χ : Chars G C} : χ ∈ ball C .univ r ↔ ∀ i, ‖(χ (g i) : C) - 1‖ ≤ r := by
  refine ⟨fun h i => h _ trivial, fun h => ?_⟩
  obtain h1 | h1 := lt_or_ge r 1
  · rw [← ball_of_dense h0 h1 hg.dense]; exact Set.forall_mem_range.2 h
  · exact fun x _ => (norm_sub_one_lt χ x).le.trans h1

theorem ext (h : ∀ i, (χ (g i) : C) = ψ (g i)) : χ = ψ := ext_val fun x => eq_of_div_eq_one <| by
  simpa [sub_eq_zero] using (hg.mem_ball (χ := χ / ψ) le_rfl).2 (by simp [h]) x trivial

variable [Fintype σ]

theorem unif (h1 : r < 1) (hf : Approx (ball C .univ r) f) : UnifLim (mons C g) (ball C .univ r) f := by
  classical
  have hB : UnifLim.Bdd (mons C g) (ball C .univ r) := by rintro _ ⟨m, rfl⟩; exact ⟨_, fun _ => norm_mon_le g m⟩
  refine hf.unif.comp hB id (fun _ h => h) ?_
  rintro _ ⟨x, rfl⟩
  refine .of_approx 1 fun ε hε => ?_
  obtain ⟨y, hy, k⟩ := (dense_submonoidClosure_iff_subgroupClosure.2 hg.dense).inter_nhds_nonempty
    (((continuous_const (y := x)).div' continuous_id).tendsto' x 1 (by simp) ((affinoid_ball (C := C) h1).equi ε hε))
  refine ⟨fun χ => χ y, ?_, fun χ h => ?_⟩
  swap
  · simpa [div_sub_one, norm_eq_one] using k χ h
  clear k
  induction hy using Submonoid.closure_induction with
  | one => simpa using UnifLim.const 1
  | mul _ _ _ _ a b => simpa using a.mul hB b
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact ((UnifLim.of_mem (M := mons C g) ⟨Pi.single i 1, rfl⟩).add (.const 1)).congr fun χ _ => by simp [mon, Pi.single_apply]

variable [CompleteSpace C]

theorem existsUnique (x : σ → C) (h : ∀ i, ‖x i‖ < 1) : ∃! χ : Chars G C, ∀ i, (χ (g i) : C) - 1 = x i := by
  obtain ⟨χ, k, -⟩ := exists_of_free hg.free (x + 1) (by simpa)
  exact ⟨χ, by simp [k], fun ψ h => hg.ext fun i => by simp [k, ← h]⟩

theorem exists_diag {x : C} (h1 : ‖x‖ < 1) (h : ‖x‖ ≤ r) : ∃ χ ∈ ball C .univ r, ∀ m, mon g m χ = x ^ ∑ i, m i := by
  obtain ⟨χ, k, -⟩ := hg.existsUnique (fun _ => x) fun _ => h1
  exact ⟨χ, (hg.mem_ball ((norm_nonneg _).trans h)).2 fun i => by rwa [k], by simp [mon, k, Finset.prod_pow_eq_pow_sum]⟩

variable [IsAlgClosed C]

theorem rot (h0 : 0 ≤ r) : Rot (ball C .univ r) (mon g) := fun m n h => by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  obtain ⟨z, z1, z2⟩ := exists_rot C (Nat.cast_injective.ne hi)
  refine ⟨fun k => z ^ k i, by simp [z1], by simpa using z2, fun χ hχ => ?_⟩
  have e (j) (x : C) : ‖(if j = i then z else 1) * x‖ = ‖x‖ := by split_ifs <;> simp [z1]
  obtain ⟨ψ, k, -⟩ := hg.existsUnique _ fun j => (e j _).trans_lt (norm_sub_one_lt χ (g j))
  refine ⟨ψ, (hg.mem_ball h0).2 fun j => by rw [k, e]; exact hχ _ trivial, fun l => ?_⟩
  simp only [mon, k, mul_pow, Finset.prod_mul_distrib]
  simp

theorem exists_mon_ne (h0 : 0 < r) (m : σ → ℕ) : ∃ χ ∈ ball C .univ r, mon g m χ ≠ 0 := by
  obtain ⟨x, x0, -, hx⟩ := exists_norm_btwn p C (lt_min one_pos h0) (lt_min one_pos h0)
  obtain ⟨χ, h, k⟩ := hg.exists_diag (lt_min_iff.1 hx).1 (lt_min_iff.1 hx).2.le
  exact ⟨χ, h, k m ▸ pow_ne_zero _ x0⟩

theorem weight (h0 : 0 < r) (h1 : r ≤ 1) {c : C} {m : σ → ℕ} (h : ∀ χ ∈ ball C .univ r, ‖c * mon g m χ‖ ≤ M) :
    ‖c‖ * r ^ ∑ i, m i ≤ M := by
  have := rim_neBot_of_pos p C h0
  refine le_of_tendsto (((tendsto_norm_rim (C := C) r).pow _).const_mul _) ((rim_hasBasis_annuli r).eventually_iff.2 ⟨0, h0, fun x hx => ?_⟩)
  obtain ⟨χ, hχ, k⟩ := hg.exists_diag (hx.2.trans_le h1) hx.2.le
  simpa [k] using h χ hχ

theorem approx_iff (h0 : 0 < r) (h1 : r < 1) : Approx (ball C .univ r) f ↔ ∃ a : (σ → ℕ) → C,
    Tendsto (fun m => ‖a m‖ * r ^ ∑ i, m i) cofinite (𝓝 0) ∧
    ∀ χ ∈ ball C .univ r, HasSum (fun m => a m * mon g m χ) (f χ) := by
  refine ⟨fun h => ?_, fun ⟨a, h, k⟩ => ?_⟩
  · have hN : ∀ e ∈ mons C g, ∃ m, ∀ χ ∈ ball C .univ r, e χ = mon g m χ := fun _ ⟨m, h⟩ => ⟨m, by simp [h]⟩
    obtain ⟨a, ha⟩ := (hg.rot h0.le).exists_series (hg.exists_mon_ne h0) hN (hg.unif h1 h)
    exact ⟨a, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ((hg.rot h0.le).uniform hN (hg.unif h1 h) ha hε).mono
      fun m k => by simpa [abs_of_pos h0] using hg.weight h0 h1.le k, ha⟩
  · exact (UnifLim.tsum (fun m => ((Hol.const (a m)).mul (hol_mon g m) _ (affinoid_ball h1)).unif) fun ε hε =>
      (h.eventually_le_const hε).mono fun m h χ hχ => (norm_mul_le_of_le le_rfl (norm_mon_le g m hχ)).trans h).approx.congr
      fun χ h => (k χ h).tsum_eq

theorem unique (h0 : 0 < r) (hε : 0 < ε) {a b : (σ → ℕ) → C} (ha : ∀ χ ∈ ball C .univ r, HasSum (fun m => a m * mon g m χ) (f χ))
    (hb : ∀ χ ∈ ball C .univ ε, HasSum (fun m => b m * mon g m χ) (f χ)) : a = b :=
  (hg.rot (lt_min h0 hε).le).unique (hg.exists_mon_ne (lt_min h0 hε)) (fun χ h => ha χ (ball_mono (min_le_left _ _) h))
    fun χ h => hb χ (ball_mono (min_le_right _ _) h)

end TorusBasis
end ArtinSoluble.L
