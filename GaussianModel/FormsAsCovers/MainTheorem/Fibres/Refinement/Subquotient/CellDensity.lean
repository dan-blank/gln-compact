import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.ModuleRounding
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.MeanDensity

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)
open Transport (Dom IsAmple)
open Period (Profile IsDenseProfileMonoid Window)

variable {P P' A' F K : Type} [OpField F] [Divisors P] [Divisors P'] [Ring A'] [Ring K] [Algebra ℚ K] [BigLength K] {d d' : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {J : Site ↪ Site} {a b h o Φ z z' : Deg H} {e ε l l' : ℝ} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {near} {Z ρ}
  {F' : Tests.Filtration (convex P') d' A'} {w w' : P' → ℝ} {O : Finer.Over (Y.all.deg H)} {V : GrMod O.deg (GenericFibreTheory.Rational.Spaces K)} {y y' : Deg H}
  {Q : Subquotient L J near} {α : Acts F' w w' O (Y.all.cox H) y y'} {φ : O.B' →+* ℕ → Y.flat.Fn} {A : Language.Rich (O.axes (Y.all.axes H))}

local notation "𝐭" => twists Φ z z'

theorem le_of_integrals {Y : GaussianFoundations.Flow} {𝒯} (k : IsDenseProfileMonoid (Z := Y) 𝒯) {g : Y → ℝ} (cont : Continuous g) {r s C} (le : ∀ ψ ∈ 𝒯, Window r s ψ → ∫ y, ψ y * g y ≤ C * ∫ y, ψ y) {y}
    (near : |Y.pos y - s| < r) : g y ≤ C := not_lt.1 fun lt => by
  obtain ⟨f, one, zero, compact, mem⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := y)) (t := {y | C < g y ∧ |Y.pos y - s| < r}ᶜ)
    ((isOpen_lt continuous_const cont).and (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl (by simp [lt, near])
  have sub : tsupport (fun y => (f y - 1 / 2) ⊔ 0) ⊆ {y | 1 / 2 ≤ f y} := closure_minimal (fun y m => le_of_not_gt fun l : f y < 1 / 2 => m (sup_eq_right.2 (by linarith))) (isClosed_le continuous_const f.2)
  obtain ⟨χ, m, low, high⟩ := k.between (φ := fun y => (f y - 1 / 2) ⊔ 0) (ψ := f) ⟨fun _ => le_sup_right, by fun_prop, compact.comp_left (g := fun t => (t - 1 / 2) ⊔ 0) (by simp)⟩
    ⟨(mem · |>.1), f.2, compact⟩ fun y m => have : 1 / 2 ≤ f y := sub m; max_lt (by linarith) (by linarith)
  have p := k.profile m
  have inside {y} (n : χ y ≠ 0) := not_not.1 fun o => n (((high y).trans_eq (zero o)).antisymm (p.1 y))
  have := (p.2.mul (cont.sub (continuous_const (y := C)))).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := MeasureTheory.volume) p.3.mul_right
    (fun y => (eq_or_ne (χ y) 0).elim (by simp [·]) fun n => mul_nonneg (p.1 y) (sub_pos.2 (inside n).1).le) (x := y) (mul_pos ((low y).trans_lt' (by norm_num [one rfl])) (sub_pos.2 lt)).ne'
  simp only [Pi.mul_apply, Pi.sub_apply, mul_sub] at this
  rw [MeasureTheory.integral_sub (by exact (p.2.mul cont).integrable_of_hasCompactSupport p.3.mul_right) ((p.2.integrable_of_hasCompactSupport p.3).mul_const C), MeasureTheory.integral_mul_const] at this
  linarith [le χ m ⟨p, (inside · |>.2)⟩]

local notation "𝐍" => rowCount d (Summit.Generic.reach d)

def twistCount (d : ℕ) [NeZero d] : ℕ := 4 * rowCount d (Summit.Generic.reach d) * (rowCount d (Summit.Generic.reach d) + 1) + 2 * rowCount d (Summit.Generic.reach d) + 6

variable {k ι ι' : Type} [Field k] [NumberField k] {W : GaussianFoundations.Flow} {𝓑 : Period.Boxes k W ι'} {𝒯} {𝓡} {ψ : W → ℝ} {U : Set O.B'} {m : ι → ℕ} {u : ℝ × ℝ} {s : ℝ}
  (C : Finer.Cover K α A 𝓡 𝓑 𝒯) (D : Summit.Generic.Scale ι (Y.all.rich H))

variable (A h Φ z z') in
def roundingRows (M p : ℝ) : Set (Deg H) := {c | (∃ k ≤ twistCount d, ∃ u, Fits (twistCount d) M p u ∧ k • h + twists Φ z z' u = c) ∧
  c ∈ A.nef ∧ twistCount d • (h + M • twists Φ z z' 1 + p • z) - c ∈ A.nef}

theorem mem_roundingRows (slant : Slant X Φ.1 z.1 z'.1 e) (nef : ∀ {g}, g ∈ A.nef ↔ IsConvex g.1) (round : h ∈ A.nef) {M p : ℝ} (le : u ∈ Set.Icc 0 (p, M)) {n : ℕ}
    (few : n ≤ Summit.Generic.reach d) : n • (h + 𝐭 (0, u)) ∈ roundingRows h Φ z z' A M p := by
  obtain ⟨⟨a : 0 ≤ u.1, b : 0 ≤ u.2⟩, x : u.1 ≤ p, y : u.2 ≤ M⟩ := le
  replace few : n ≤ twistCount d := by have := le_rowCount (r := d) (L := Summit.Generic.reach d); unfold twistCount; omega
  have M0 := b.trans y; have pos : 0 ≤ ((0, n * u.1, n * u.2) : ℝ × ℝ × ℝ) := ⟨le_rfl, by dsimp; positivity, by dsimp; positivity⟩
  refine ⟨⟨n, few, _, ⟨pos, by dsimp; positivity, by dsimp; gcongr, by dsimp; gcongr⟩, ?_⟩, nsmul_mem (add_mem round (nef.2 (slant.isConvex (u := (0, u)) ⟨le_rfl, a, b⟩))) n, Set.mem_of_eq_of_mem ?_
    (add_mem (Robustness.Ranks.nef_sub round few) (nef.2 (slant.isConvex (u := (twistCount d * M, twistCount d * (M + p) - n * u.1, twistCount d * M - n * u.2))
      ⟨by dsimp; positivity, sub_nonneg.2 (by gcongr; linarith), sub_nonneg.2 (by gcongr)⟩)))⟩ <;> (ext; simp [twists]; ring)

variable (h Φ z z' l' ψ m u s) in
structure AreLevels (j : ι') : Prop where
  top : Tendsto m D.𝒰 atTop
  ample : IsAmple A h
  degree (i : ι) : D.h i = h + (s * m i) • twists Φ z z' 1
  unit (i : ι) : (D.κ i).unit = {(Y.all.cox H).form (twists Φ z z' (0, u))}
  nonneg : 0 ≤ u
  large : 3 * (⌈(4 * d' + 3) * ((∫ y, ψ y) + 1)⌉₊ * l') ≤ s
  suits : ∀ᶠ i in D.𝒰, C.Suits ψ (m i) 𝐍 (D.κ i) (D.h i) (sections α) j

variable {C D} {j : ι'} (f : Q.Feeds z z' l l' α φ) (mod : Q.IsModule O φ V) (t : Q.IsTrue a o T Z ρ) (slant : Slant X Φ.1 z.1 z'.1 e) (legs : AreLegs z z' T) (inside : IsInside (b - a))
  (nef : ∀ {g}, g ∈ A.nef ↔ IsConvex g.1) (levels : AreLevels h Φ z z' l' ψ m u s C D j)
include f levels

theorem AreLevels.bounds : 0 ≤ ∫ y, ψ y ∧ 0 < s ∧ ((∫ y, ψ y) + 1) * l' ≤ s := by
  have p : 0 ≤ ∫ y, ψ y := MeasureTheory.integral_nonneg (C.supply.profile levels.suits.exists.choose_spec.mem).1
  have := f.legs.1.2
  have l : ((∫ y, ψ y) + 1) * l' ≤ s := by grw [← levels.large, ← Nat.le_ceil, ← sub_nonneg]; ring_nf; positivity
  exact ⟨p, l.trans_lt' (by positivity), l⟩

theorem AreLevels.tendsto : Tendsto (fun i => s * m i) D.𝒰 atTop := (tendsto_natCast_atTop_atTop.comp levels.top).const_mul_atTop (levels.bounds f).2.1

omit f in
theorem AreLevels.row {i c N} : c ∈ baseRows (D.h i) (D.κ i) N → ∃ k ≤ 2 * N, ∃ v ∈ Set.Icc 0 u,
    c = (k + 1) • h + 𝐭 ((k + 1) * (s * m i), (k + 1) * (s * m i) - v.1, (k + 1) * (s * m i) - v.2) := by
  rw [baseRows, levels.unit, levels.degree]
  rintro ⟨_, rfl | rfl, k, l, rfl⟩
  exacts [⟨k, l, 0, ⟨le_rfl, levels.nonneg⟩, (sub_zero _).trans (by ext; simp [twists]; ring)⟩, ⟨k, l, u, ⟨levels.nonneg, le_rfl⟩, by ext; simp [twists]; ring⟩]

include slant nef

theorem AreLevels.rows : ∀ᶠ i in D.𝒰, ∀ᶠ p : ℕ in atTop, ∀ c ∈ allRows y y' (D.h i) (D.κ i) 𝐍 p (m i * ((∫ y, ψ y) + 1)),
    (∃ k ≤ twistCount d, ∃ u, Fits (twistCount d) (s * m i) (4 * p * l) u ∧ k • h + 𝐭 u = c) ∧ c ∈ A.nef ∧ twistCount d • (h + (s * m i) • 𝐭 1 + (4 * p * l) • z) - c ∈ A.nef := by
  obtain ⟨⟨l0, l1⟩, -, s0, slow⟩ := And.intro f.legs.1 (levels.bounds f)
  unfold twistCount; generalize 𝐍 = N
  filter_upwards [(levels.tendsto f).eventually_ge_atTop u.1, (levels.tendsto f).eventually_ge_atTop (2 * u.2)] with i l₁ l₂
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const l0).eventually_ge_atTop (s * m i)]
  rintro p l₃ _ ⟨c, o, ⟨x, t⟩, ⟨⟨x0 : 0 ≤ x, t0 : 0 ≤ t⟩, x1, t1⟩, rfl⟩
  obtain ⟨k, le, v, ⟨⟨v₁ : 0 ≤ v.1, v₂ : 0 ≤ v.2⟩, v₃, v₄⟩, rfl⟩ := levels.row o
  dsimp only at x1 t1 ⊢
  replace t1 : t * l' ≤ s * m i := by grw [t1, ← slow]; linarith only
  have M0 : 0 ≤ s * m i := by positivity
  generalize s * m i = M at *
  replace x1 := mul_le_mul_of_nonneg_right x1 l0.le; have k1 : k * M ≤ 2 * N * M := by gcongr; exact mod_cast le
  have : 0 ≤ k * M ∧ 0 ≤ x * l ∧ 0 ≤ t * l' ∧ 0 ≤ N * (N + 1) * M ∧ 0 ≤ N * (N + 1) * (p * l) := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  have := mul_le_mul_of_nonneg_left l₃ N.cast_nonneg
  have pos : 0 ≤ ((k + 1) * M, (k + 1) * M - v.1 + x * l, (k + 1) * M - v.2 + t * l') := by refine ⟨?_, ?_, ?_⟩ <;> dsimp <;> linarith
  refine ⟨⟨k + 1, by omega, _, ⟨pos, le_trans (by dsimp; linarith) (mul_le_mul_of_nonneg_right (b := 2) (by norm_cast; omega) pos.2.2), ?_, ?_⟩, ?_⟩,
    Set.mem_of_eq_of_mem ?_ (add_mem (nsmul_mem levels.ample.nef (k + 1)) (nef.2 (slant.isConvex pos))), Set.mem_of_eq_of_mem ?_
      (add_mem (A.nef.smul_mem (r := (4 * N * (N + 1) + 2 * N + 6 : ℝ) - (k + 1)) (sub_nonneg.2 (by norm_cast; omega)) levels.ample.nef) (nef.2 (slant.isConvex
        (u := (4 * N * (N + 1) + 2 * N + 6 : ℝ) • (M, M + 4 * p * l, M) - ((k + 1) * M, (k + 1) * M - v.1 + x * l, (k + 1) * M - v.2 + t * l')) (by
          refine ⟨?_, ?_, ?_⟩ <;> dsimp <;> linarith))))⟩
  iterate 2 push_cast; linarith
  all_goals rw [f.plane_eq (Φ := Φ)]; ext; simp [twists]; ring

variable (corner : ∀ p, w p = 0 → 0 < w' p → zeros C.Ω p = 0)
include mod t legs inside corner

set_option quotPrecheck false in
local notation "𝕋" => Tests.Cox.sheaves (Y.all.cox H) (Y.all.rich H).regular K

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
