import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.MeanTests
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ConstantSlopes

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory RamanujanBound RamanujanBound.Axes Grand.GradedComplexes Filter Topology Transport Finset Robustness.Ranks Generic
open Grand.Limit (Divisors)
open FormsAsCovers.Tests (Cox RegularFrom)
open FormsAsCovers.Tests.Cox (ob)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] [Algebra ℚ R] {O : Over 𝒜} {z z' h : G} {κ : Kind 𝒜} {M : GrMod O.deg (GenericFibreTheory.Rational.Spaces R)} {W : Set G} {η μ ε ρ ζ : ℝ} {N : ℕ}

local notation "𝐩" => plane z z'

variable (z z' M) in
def HasRanks (y : Axes.Form O.deg) (F : Finset (Query 𝒜 W)) (σ τ : Query 𝒜 W → ℝ) (ε : ℝ) : Prop := ∃ (V : _) (n : ℕ) (u : ℕ → ℝ × ℝ), IsQuot y M V ∧ 0 < n ∧ 0 ≤ u ∧
  ∀ q ∈ F, ∀ᶠ p : ℕ in atTop, ∑ i ∈ range n, (letI g := y.g + plane z z' (u i) + p • z
    |∑ l, len (V.obj (q.b l + g)) - τ q * p| + |mrank (q.a · + g) (q.b · + g) (O.hom <| q.s · ·) V - σ q * p|) ≤ n * (ε * p)

theorem HasRanks.mono {y σ τ} {F : Finset (Query 𝒜 W)} (l : η ≤ ε) : HasRanks z z' M y F σ τ η → HasRanks z z' M y F σ τ ε :=
  fun ⟨V, n, u, a, b, c, k⟩ => ⟨V, n, u, a, b, c, fun q m => (k q m).mono fun _ x => x.trans (by gcongr)⟩

variable (h κ N) in
def baseRows : Set G := {c | ∃ u ∈ insert 1 κ.unit, ∃ k ≤ 2 * N, (k + 1) • h - u.g = c}

variable (z z' h κ N) in
def allRows (p : ℕ) (θ : ℝ) : Set G := .image2 (· + plane z z' ·) (baseRows h κ N) (.Icc 0 ((4 * N * (N + 1) + 5) * p, θ))

theorem mem_baseRows {L c} (l : L ≤ N) : c ∈ window κ h L → c ∈ baseRows h κ N := by
  rintro ⟨n, m, k⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (mem_Icc.1 m).1
  rw [mem_Icc] at m
  obtain rfl | ⟨u, o, rfl⟩ := k
  exacts [⟨1, .inl rfl, n, by omega, sub_zero _⟩, ⟨u, .inr o, n, by omega, rfl⟩]

set_option maxHeartbeats 800000 in
theorem HasRanks.eventually {y j e θ Θ σ τ} {F : Finset (Query 𝒜 W)} (k : HasRanks z z' M y F σ τ (ε / (8 * (#F + 1)))) (even : ∀ c ∈ baseRows h κ N, IsEven y j M c z z' ζ e)
    (few : κ.unit.Finite) (sub : W ⊆ baseRows h κ N) (pos : 0 < ε) (ζ0 : 0 < ζ) (dj : j.g = z) (θ0 : 0 ≤ θ) (dy : y.g = 𝐩 θ) (le : θ.2 ≤ Θ) : ∀ᶠ p : ℕ in atTop, ∃ V, ∃ a ≥ 0,
    IsBoxOf 𝔸 (usedRows κ h z N p) (allRows z z' h κ N p Θ) M (j ^ p) y (𝐩 a) V ((16 * N * (N + 1) + 18) * (ζ * p)) ∧ ∀ q ∈ F, |q.rank V - σ q * p| ≤ 4 * (ε * p) := by
  obtain ⟨V, n, u, quot, n0, u0, near⟩ := k
  choose M₁ q₁ using fun p : ℕ => exists_quot (j ^ p) M
  choose M₂ q₂ using fun p => exists_quot y (M₁ p)
  have fin : (baseRows h κ N).Finite := (few.insert 1).image2 _ (Set.finite_Iic (2 * N))
  replace near := F.eventually_all.2 near
  filter_upwards [near, (tendsto_id.const_mul_atTop' three_pos).eventually near, (tendsto_id.const_mul_atTop' four_pos).eventually near, (range n).eventually_all.2 fun i _ =>
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((u i).1 + θ.1)).and <| (fin.eventually_all.2 fun c m => (Iic (N + 1)).eventually_all.2 fun k _ =>
      (even c m).eventually ζ0 dj θ0 dy q₁ q₂ (Nat.le_add_left 3 (4 * N * k)) (u0 i).1 (u0 i).2).and <| F.eventually_all.2 fun q _ => eventually_all.2 fun l =>
        ((even _ (sub (q.b l).2)).fast _ (add_nonneg θ0 (u0 i))).le (ε / (q.n + 1)) (by positivity)] with p l₁ l₃ l₄ good
  let err (q : Query 𝒜 W) (i p : ℕ) := letI g := y.g + 𝐩 (u i) + p • z
    |∑ l, len (V.obj (q.b l + g)) - τ q * p| + |mrank (q.a · + g) (q.b · + g) (O.hom <| q.s · ·) V - σ q * p|
  obtain ⟨i, m, small⟩ := exists_le_of_sum_le (nonempty_range_iff.2 n0.ne') (f := fun i => ∑ q ∈ F, (err q i p + err q i (3 * p) + err q i (4 * p))) (g := fun _ => ε * p) <| by
    rw [sum_comm]; simp only [sum_add_distrib (s := range n)]
    refine (sum_le_card_nsmul _ _ _ fun q m => add_le_add_three (l₁ q m) (l₃ q m) (l₄ q m)).trans (le_of_eq_of_le (b := #F / (#F + 1) * (n * (ε * p))) (by simp; field_simp; ring) ?_)
    grw [div_le_one_of_le₀ (by simp) (by positivity)]; simp
  obtain ⟨big, box, fast⟩ := good i m
  have δ0 : 0 ≤ (u i).1 := (u0 i).1; have θ₁ : 0 ≤ θ.1 := θ0.1; have θ₂ : 0 ≤ θ.2 := θ0.2
  refine ⟨_, (4 * p + (u i).1, 0) + θ, add_nonneg ⟨by dsimp; positivity, le_rfl⟩ θ0, ⟨_, _, e ((u i).2 • z'), q₁ p, q₂ p, rfl, ?_⟩, fun q m => ?_⟩
  · rintro _ ⟨v, o, k, l, f, lf, rfl⟩
    have base : _ ∈ baseRows h κ N := ⟨v, o, k, l, rfl⟩
    generalize (k + 1) • h - v.g = c at base
    generalize ea : c + (4 * N * f * p) • z + 𝐩 ((4 * p + (u i).1, 0) + θ) = a
    obtain ⟨x₁, x₂, x₃⟩ := box c base f (mem_Iic.2 lf) a (by simp only [← ea, dy, map_add, plane_apply]; module)
      (c + (4 * N * f * p) • z + (e ((u i).2 • z')).g + 𝐩 ((4 * p + (u i).1, 0) + θ)) (by rw [← ea, (even c base).deg, add_right_comm])
    have more : (4 * (4 * N * f + 3 : ℕ) + 6) * (ζ * p) ≤ (16 * N * (N + 1) + 18) * (ζ * p) := by gcongr ?_ * _; norm_cast; nlinarith
    have : 0 ≤ (16 * N * (N + 1) + 18) * (ζ * p) := by positivity
    have mem {a} (s t : ℝ) (x : s ∈ Set.Icc 0 4) (y : t ∈ Set.Icc 0 1) (eq : c + 𝐩 ((4 * N * f + s) * p + (u i).1 + t * θ.1, t * θ.2) = a) : a ∈ allRows z z' h κ N p Θ := by
      obtain ⟨⟨s0, s1⟩, t0, t1⟩ := And.intro x y
      exact ⟨c, base, _, ⟨⟨by dsimp; positivity, by dsimp; positivity⟩, by dsimp only; grw [s1, t1, lf]; push_cast; linarith only [big], by dsimp only; grw [t1, one_mul, le]⟩, eq⟩
    refine ⟨by linarith only [x₁, more, this], by linarith only [x₂, more, this], fun b m => and_assoc.1 ⟨?_, (x₃ b m).trans_le (le_add_of_nonneg_right this)⟩⟩
    obtain rfl | rfl := List.mem_pair.1 m
    · refine ⟨mem 4 1 (by simp) (by simp) ?_, mem 3 1 (by norm_num) (by simp) ?_⟩ <;> simp only [← ea, pow_g, dj, map_add, plane_apply] <;> module
    refine ⟨mem 4 0 (by simp) (by simp) ?_, mem 3 0 (by norm_num) (by simp) ?_⟩ <;> simp only [← ea, pow_g, dj, dy, map_add, plane_apply] <;> module
  have deg := (even _ ⟨1, .inl rfl, 0, by simp, rfl⟩).deg
  refine le_of_eq_of_le (congrArg (|· - σ q * p|) ?_) (((q₁ p).swap (q₂ p) quot).mrank_long (fun i j => O.mem (q.mem i j)) (x := e z ^ (3 * p)) (τ := τ q * p) (g := y.g + 𝐩 (u i))
    (by simp only [pow_g, deg, dj, mul_smul]) ((sum_le_card_nsmul _ _ _ fun l _ => ((q₂ p).coker_le _).trans (le_of_eq_of_le ?_ (fast q m l (q₁ p) (3 * p)))).trans ?_) ?_)
  · have eq (c) : c + (e ((u i).2 • z')).g + 𝐩 ((4 * p + (u i).1, 0) + θ) = c + (y.g + 𝐩 (u i) + 4 • (j ^ p).g) := by simp only [deg, pow_g, dj, dy, map_add, plane_apply]; module
    simp only [← eq]
    exact congrArg (RamanujanBound.rank <| Limits.biproduct.matrix ·) (funext₂ fun i j => GrMod.restrict_act _ _ _ _ (q.mem i j))
  · refine congrArg₂ (fun a b => len ((M₁ p).obj b) - rank ((M₁ p).act a b _)) ?_ ?_ <;> simp only [deg, pow_g, dj, dy, map_add] <;> module
  · grw [card_fin, nsmul_eq_mul, ← mul_assoc, mul_div_left_comm, div_le_one_of_le₀ (by simp) (by positivity), mul_one]
  replace small := (single_le_sum (fun _ _ => by positivity) m).trans small
  have p0 (p) : 0 ≤ err q i p := by positivity
  suffices ∀ n ∈ [1, 3, 4], err q i (n * p) ≤ ε * p by simpa only [err, pow_g, dj, mul_smul, Nat.cast_mul, mul_left_comm (σ q), mul_left_comm (τ q)]
  simp only [List.forall_mem_cons, one_mul]
  exact ⟨by linarith [p0 (3 * p), p0 (4 * p)], by linarith [p0 p, p0 (4 * p)], by linarith [p0 p, p0 (3 * p)], nofun⟩

variable [NeZero r] {P P' A' k ι ι' : Type} {K : Cox 𝔸 P} [Divisors P'] [Ring A'] {d : ℕ} {F : Tests.Filtration (convex P') d A'} {w w' : P' → ℝ} {α : Acts F w w' O K z z'}
  {A : Language.Rich (O.axes 𝔸)} {𝓡 : Set (Axes.Form O.deg)} [Field k] [NumberField k] {Y : GaussianFoundations.Flow} {𝓑 : Period.Boxes k Y ι'} {𝒯 : AddSubmonoid (Y → ℝ)} (X : Cover R α A 𝓡 𝓑 𝒯)

variable (reg : RegularFrom 𝔸 0) {A₀ : Language.Rich 𝔸} (D : Scale ι A₀) [HasStandard 𝔸] {ω : ι → ℝ → ℝ} {ν : ℝ → ℝ}

local notation "𝕋" => K.sheaves reg R
local notation "𝐍" => rowCount r (reach r)

end FormsAsCovers.Summit.Fibres.Finer
