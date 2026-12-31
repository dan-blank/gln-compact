import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.GreenApproximation
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.PointsToComplexes

namespace FormsAsCovers.Infinity.True.Single

open Tests Filter Topology Finset FormsAsCovers.Infinity.Norm Setup Near.Arch
open MvPolynomial (X)

variable {P ι : Type} [Fintype ι] {Y : Space P} {m l q : ℕ} {F : Setup Y} {Z : Y.Convex} {τ V W D S v : P → ℝ} {U : Ultrafilter P} {π : Patches P} {y₀ η a b c d R K : ℝ}
  {ξ Q : Tests.Poly P} {g : F.coords} {ζ : ℕ → Tests.Poly P}

def HasScaleNormBound (F : Setup Y) (Z : Y.Convex) (U : Ultrafilter P) (ξ : Tests.Poly P) (a b : ℝ) : Prop := ∀ N : ℕ, ‖(long N F Z).cls (F.near F.z U) ξ‖ ≤ a / (N + 1) + b

theorem HasScaleNormBound.mono (h : HasScaleNormBound F Z U ξ a b) (l : a ≤ c) (k : b ≤ d) : HasScaleNormBound F Z U ξ c d := fun N => by grw [h N, l, k]

theorem HasScaleNormBound.add (h : HasScaleNormBound F Z U ξ a b) (k : HasScaleNormBound F Z U Q c d) : HasScaleNormBound F Z U (ξ + Q) (a + c) (b + d) := fun N => by
  grw [map_add, norm_add_le, h N, k N, add_div, add_add_add_comm]

theorem HasScaleNormBound.congr (h : HasScaleNormBound F Z U ξ a b) (i : ξ ∈ F.polys) (j : Q ∈ F.polys) (e : F.cls (F.near F.z U) Q = F.cls (F.near F.z U) ξ) : HasScaleNormBound F Z U Q a b :=
  fun N => cls_long (N := N) (Z := Z) j i e ▸ h N

theorem hasScaleNormBound_mul (tame : v ∈ F.Tame) (p : 0 < R) (d : Y.Dominates (R • Z.1) v) (mem : Q ∈ F.polys) (h : ‖F.cls (F.near F.z U) Q‖ ≤ c) :
    HasScaleNormBound F Z U (X v * Q) (R * largeScaleNormConstant F Z * c) 0 := fun N => by
  rw [map_mul, add_zero, mul_div_right_comm]
  exact norm_mul_le_of_le ((exists_scale_free_class_norm_bound F Z).choose_spec.2 N _ v tame R p (semi_of_convex d.1) (semi_of_convex d.2)) ((norm_long mem).trans h)

structure IsSingle (A : Norm.Atlas (m + 2) F.toFibre) (S : P → ℝ) (ω Δ : Point (m + 2) → Jet (m + 2)) (b : Finset ℂ) : Prop where
  closed : ∀ x ∈ A.points S, (Δ x).2 = -(ω x).2
  green : Approaches A S (m + 1) Δ
  bounded : ∃ B, ∀ {t x}, x ∈ A.points S → Beside A t x → ∃ y, Same A.Γ x y ∧ Size (A.short y) (2 * (m + 1)) (Δ y).1 B
  short : ∀ ε > 0, ∀ᶠ δ in 𝓝 0, ∀ {t x}, x ∈ A.points S → Beside A t x → t ≤ δ → (∃ c ∈ b, ‖detAt x - c‖ ≤ δ) →
    ∃ y, Same A.Γ x y ∧ Size (A.short y) (2 * (m + 1)) (Δ y).1 ε

theorem exists_exp_le (q : ℕ) : ∃ C > 0, ∀ l : ℕ, Real.exp (-l / 2) * (l + 2) ^ q ≤ C / (l + 2) := ⟨2 ^ (q + 1) * (Real.exp 1 * (q + 1).factorial), by positivity, fun l => by
  have := (div_le_iff₀ (by positivity)).1 (Real.pow_div_factorial_le_exp ((l + 2) / 2) (by positivity) (q + 1))
  rw [div_pow, div_le_iff₀ (by positivity), add_div, div_self two_ne_zero, Real.exp_add] at this
  grw [le_div_iff₀ (by positivity), mul_assoc, ← pow_succ, this, neg_div, Real.exp_neg]; apply le_of_eq; field_simp⟩

variable {A : ι → Norm.Atlas (m + 2) F.toFibre} {ω Δ : ι → Point (m + 2) → Jet (m + 2)}

theorem near_of_converges {n} {A : Norm.Atlas n F.toFibre} {b : Finset ℂ} {x δ} (conv : A.Converges U x) (mem : x ∈ A.Ω)
    (h : ∀ᶠ p in U, ∀ x ∈ A.Ω, A.At p x → ∃ c ∈ b, ‖detAt x - c‖ ≤ δ) : ∃ c ∈ b, ‖detAt x - c‖ ≤ δ := by
  by_contra! far
  obtain ⟨p, h, y, ⟨mem, far⟩, on⟩ := (h.and (conv _ (inter_mem (A.isOpen.mem_nhds mem) (b.eventually_all.2 fun c m =>
    (Polar.continuous_det.sub continuous_const).norm.continuousAt.eventually_const_lt (far c m))))).exists
  exact (h y mem on).elim fun c h => h.2.not_gt (far c h.1)

theorem sum_cases (slender : ∀ k, IsSlender (A k).At F.z τ V W y₀ η) (fit : ∀ k, Fit (A k) y₀) (one : y₀ ≤ 1)
    (apart : ∀ {j k p x y}, (A j).At p x → (A k).At p y → x ∈ (A j).Ω → y ∈ (A k).Ω → j = k) {G : ι → List (Term F (m + 1))} (dies : ∀ k, ∀ a ∈ G k, IsNegligibleCoordinate (A k) a.f)
    (level : Level F W l U) (on : ∀ᶠ p in U, 0 < V p) (g) : ((∀ k, (A k).Escapes F.z U) → F.cls (F.near F.z U) (∑ k, poly g (G k)) = 0) ∧
    ∀ k, ∀ x ∈ (A k).Ω, (A k).Converges U x → F.cls (F.near F.z U) (∑ k, poly g (G k)) = F.cls (F.near F.z U) (poly g (G k)) := by
  have zero k (esc : ∀ x ∈ (A k).Ω, ¬(A k).Converges U x) : F.cls (F.near F.z U) (poly g (G k)) = 0 := by
    obtain ⟨C, near⟩ := (slender k).near
    rw [cls_poly]
    refine List.sum_eq_zero (List.forall_mem_map.2 fun a m => mul_eq_zero_of_left (dies k a m U ⟨⟨level.pos, esc⟩, _, Real.exp_pos (-4 * (l + 1) - C), ?_⟩ g) _)
    filter_upwards [on, level, level.pos] with p on level z x m a
    exact le_trans (Real.exp_le_exp.2 (by linarith [(div_le_iff₀ z).2 level.2])) (near p x a ((A k).ne m).2.2 ((fit k).small m) on).2
  refine ⟨fun h => (map_sum ..).trans (sum_eq_zero fun k _ => zero k (h k).2),
    fun k x m conv => (map_sum ..).trans (Fintype.sum_eq_single k fun j ne => zero j fun y n c => ne ?_)⟩
  obtain ⟨p, ⟨_, n, c⟩, _, m, a⟩ := ((c _ ((A j).isOpen.mem_nhds n)).and (conv _ ((A k).isOpen.mem_nhds m))).exists
  exact apart c a n m

end FormsAsCovers.Infinity.True.Single
