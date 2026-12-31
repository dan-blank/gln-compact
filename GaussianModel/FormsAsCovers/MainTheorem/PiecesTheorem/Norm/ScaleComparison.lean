import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.RoundingPair
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.GenericRowBound

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Filter Topology Set
open Transport hiding along
open Robustness.Hodge (Under HasDeepSizeBound thinOf)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Filtration (of_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {E F : (Y.all.axes H).Mod R}
  {b g h h' k : Deg H} {a c m r K : ℝ} {ω : ℝ → ℝ} {u v : Deg H} {η : ℝ} {U : P → ℝ}
open Robustness.Hodge (gaugeOf thin_le_thinOf)
open FormsAsCovers.Shear (tw twAdd)
open scoped NNReal

variable (Y u) in
structure IsLeg : Prop where
  nef : u ∈ (Y.all.rich H).nef
  pencil (t : ℚ≥0) : ∃ x y : Axes.Form (Y.all.deg H), x.g = (t : ℝ) • u ∧ y.g = x.g ∧ (Y.all.axes H).NoZero {x.x, y.x} ∧ x.x ∈ injective Y H

theorem IsLeg.isPencil (l : IsLeg Y u) : IsPencil (Y.all.axes H) u := let ⟨x, y, a, b, n, _⟩ := l.2 1; ⟨x, y, by simpa using a, by simpa using b.trans a, n⟩

open Products.Lat GaussianFoundations QuaternionForms Grand in
theorem isLeg_deg {ι} {F : Products.Lat.Frame ι X H} (W : Stage F) (n q) : IsLeg (W.Y n) (F.deg (Dir.fast.by q) n) ∧ IsLeg (W.Y n) (F.deg (Dir.slow.by q) n) := by
  have unit (φ : X.E F.n₀) : IsUnit (Products.Lat.unit (W.Y n) φ).1 :=
    Pi.isUnit_iff.2 fun _ => (((X.chart F.n₀).x.val_isUnit φ).map (W.Y n).change.hom).map (GaussianFoundations.Laurent.UltraPower.diag _)
  have inj (x t j) : (Products.Generic.form (W.vertex x t j) n).x ∈ injective (W.Y n) H := by
    obtain ⟨φ, e⟩ : ∃ φ : X.E F.n₀, (W.vertex x t j).1 n = Products.Lat.unit (W.Y n) φ := ⟨_, rfl⟩
    exact ⟨F.deg (x.i.by t) n, ((W.vertex x t j).1 n).1, (W.vertex x t j).2 n, e ▸ unit φ, rfl⟩
  have e (i) (t : ℚ≥0) : F.deg (Dir.by i (t * q)) n = (t : ℝ) • F.deg (Dir.by i q) n := by simp only [Products.Lat.Frame.deg_by, NNRat.cast_mul, mul_smul]
  have key (x : F.Axis) (t) (z : Fin 2 → W.Scalar (x.i.by t)) {c : Deg H} (h : Divides (W.Y n) (fun j => (z j).1 n) (F.deg (x.i.by t) n) c) (i : (Products.Generic.form (z 0) n).x ∈ injective (W.Y n) H) :
      ∃ u v : Axes.Form ((W.Y n).all.deg H), u.g = F.deg (x.i.by t) n ∧ v.g = u.g ∧ ((W.Y n).all.axes H).NoZero {u.x, v.x} ∧ u.x ∈ injective (W.Y n) H :=
    ⟨Products.Generic.form (z 0) n, Products.Generic.form (z 1) n, rfl, rfl, Products.Generic.noZero_form h, i⟩
  exact ⟨⟨nef_deg .., fun t => e .fast t ▸ key F.fastAxis (t * q) (W.vertex F.fastAxis (t * q)) (Stage.divides_vertex F.fastAxis _ n) (inj F.fastAxis _ _)⟩,
    nef_deg .., fun t => e .slow t ▸ key F.slowAxis (t * q) (W.vertex F.slowAxis (t * q)) (Stage.divides_vertex F.slowAxis _ n) (inj F.slowAxis _ _)⟩

variable (Y K) in
structure AreLegs (c h k u v : Deg H) : Prop where
  fast : IsLeg Y u
  slow : IsLeg Y v
  nef : k ∈ (Y.all.rich H).nef
  dom : ∀ g ∈ [c, h, u, v], Dom (Y.all.rich H) (K • k) g

variable (X H) in
set_option maxHeartbeats 1000000 in
theorem exists_mild (K0 : 0 < K) : ∃ C > 0, ∀ {Y : X.Over} {c h k u v g}, AreLegs Y K c h k u v → g ∈ (Y.all.rich H).nef → h - g ∈ (Y.all.rich H).nef → ∀ (Q : Y.Cx H) {A B : ℕ}, 0 < A → 0 < B →
    letI E := (tw _ _ c).obj Q; letI l := h + A • u + B • v
    size l E ≤ C * (A * B) * size k Q ∧ ∀ n : ℕ, 2 * K ≤ n → ∃ z ∈ injective Y H, z ∈ Y.all.deg H ((n : ℝ)⁻¹ • (l - g)) ∧
      thin (injective Y H) l ((n : ℝ)⁻¹ • g) E + loss l ((n : ℝ)⁻¹ • (l - g)) z E ≤ C * (A * B) * (thinOf k ((n : ℝ)⁻¹ * K) Q + (2 * (n : ℝ)⁻¹ + (A : ℝ)⁻¹ + (B : ℝ)⁻¹) * size k Q) := by
  obtain ⟨C, C0, far⟩ := exists_stretch (G := Deg H) d K
  have c1 := cost_twist_constant_pos d 1
  refine ⟨8 * C * (1 + cost d 1) ^ 3, by positivity, fun {Y c h k u v g} legs ng rest Q A B A0 B0 => ?_⟩
  have sz := size_nonneg k Q
  have two {A : ℕ} (p : 0 < A) : (A + 1 : ℝ) ≤ 2 * A := mod_cast by omega
  have whole {μ : Y.Cx H → ℝ} (m : IsSize μ) : total μ (h + A • u + B • v) ((tw _ _ c).obj Q) ≤ C * (2 * A * (2 * B)) * total μ k Q := by
    have := (m.total k).nonneg Q
    grw [← two A0, ← two B0]
    simpa [Nat.cast_smul_eq_nsmul] using far m legs.1.isPencil legs.2.isPencil legs.3 legs.4 Q A B 0 0
  have sizes := whole (isSize_row 0); have losses (g x) := whole (isSize_lossAt 0 g x)
  simp only [← size_total, ← loss_total] at sizes losses
  refine ⟨sizes.trans (mul_le_mul_of_nonneg_right (by rw [← sub_nonneg]; ring_nf; positivity) sz), fun n big => ?_⟩
  have n0 : (0 : ℝ) < n := by linarith only [big, K0]
  have side {u v} (legs : AreLegs Y K c h k u v) {A B : ℕ} (A0 : 0 < A) (B0 : 0 < B) : ∃ x ∈ injective Y H, x ∈ Y.all.deg H ((n : ℝ)⁻¹ • A • u) ∧
      loss (h + B • v + A • u) ((n : ℝ)⁻¹ • A • u) x ((tw _ _ c).obj Q) ≤ 4 * C * (A * B) * (((n : ℝ)⁻¹ + (A : ℝ)⁻¹) * size k Q) := by
    obtain ⟨x, y, e, same, no, inj⟩ := legs.1.2 (A / n)
    have e' : x.g = (n : ℝ)⁻¹ • A • u := by rw [e]; push_cast; module
    have le := loss_pencil no same ((tw _ _ c).obj Q) (h + B • v) n
    have move (s : ℝ) (p : 0 ≤ s) : size (h + B • v) ((tw _ _ (c + s • u)).obj Q) ≤ C * ((s + 1) * (2 * B)) * size k Q := by
      lift s to ℝ≥0 using p
      grw [← two B0]
      simpa [Nat.cast_smul_eq_nsmul, size_total] using far (isSize_row 0) legs.1.isPencil legs.2.isPencil legs.3 legs.4 Q 0 B s 0
    have zero := move 0 le_rfl
    rw [zero_smul, add_zero] at zero
    rw [(isSize_size _).iso (twAdd (by rw [e]; push_cast; abel) Q : (tw _ _ x.g).obj ((tw _ _ c).obj Q) ≅ (tw _ _ (c + (A / n : ℝ) • u)).obj Q), e', ← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0.ne'] at le
    refine ⟨_, inj, e' ▸ x.mem, le.trans ?_⟩
    grw [zero, move _ (by positivity), ← sub_nonneg]; field_simp; ring_nf; positivity
  obtain ⟨⟨x, ix, mx, lx⟩, y, iy, my, ly⟩ := And.intro (side legs A0 B0) (side ⟨legs.2, legs.1, legs.3, fun g m => legs.4 g (by clear * - m; grind)⟩ B0 A0)
  obtain ⟨z, iz, mz⟩ := exists_injective Y ((Y.all.rich H).nef.smul_mem (inv_pos.2 n0).le rest)
  have low {g x} (l : Dom (Y.all.rich H) h g) (i : x ∈ injective Y H) (m : x ∈ Y.all.deg H ((n : ℝ)⁻¹ • g)) :
      loss (h + A • u + B • v) ((n : ℝ)⁻¹ • g) x ((tw _ _ c).obj Q) ≤ C * (2 * A * (2 * B)) * ((1 + cost d 1) * thinOf k ((n : ℝ)⁻¹ * K) Q) :=
    (losses _ _).trans (mul_le_mul_of_nonneg_left ((loss_le_thin i m).trans (thin_le_thinOf legs.3
      (smul_smul _ K k ▸ ((legs.4 h (by simp)).trans l).smul (inv_pos.2 n0).le) ((inv_mul_le_iff₀ n0).2 (by linarith only [big])) Q)) (by positivity))
  have nu := nsmul_mem legs.1.1 A; have nv := nsmul_mem legs.2.1 B; have nh := sub_add_cancel h g ▸ add_mem rest ng
  have nef := add_mem (add_mem nh nu) nv
  have dom {a b} (x : a ∈ (Y.all.rich H).nef) (y : b ∈ (Y.all.rich H).nef) (e : h + A • u + B • v - a = b) : Dom (Y.all.rich H) (h + A • u + B • v) ((n : ℝ)⁻¹ • a) :=
    one_smul ℝ (h + A • u + B • v) ▸ ((Dom.of_nef x (e ▸ y)).smul (inv_pos.2 n0).le).of_le nef n.cast_inv_le_one
  have t0 : 0 ≤ thinOf k ((n : ℝ)⁻¹ * K) Q := thin_nonneg ..
  refine ⟨_, mul_mem_injective iy (mul_mem_injective ix iz), by convert SetLike.mul_mem_graded my (SetLike.mul_mem_graded mx mz) using 2; module, ?_⟩
  rw [add_right_comm h] at lx
  grw [show (n : ℝ)⁻¹ • (h + A • u + B • v - g) = (n : ℝ)⁻¹ • (h - g) + (n : ℝ)⁻¹ • A • u + (n : ℝ)⁻¹ • B • v by module,
    loss_mul nef (smul_add (n : ℝ)⁻¹ (h - g) _ ▸ dom (add_mem rest nu) (add_mem ng nv) (by abel)) (add_comm ((n : ℝ)⁻¹ • A • u) _ ▸ SetLike.mul_mem_graded mx mz),
    loss_mul nef (dom rest (add_mem ng (add_mem nu nv)) (by abel)) mz, lx, ly, low (.of_nef rest (by rwa [sub_sub_cancel])) iz mz,
    thin_le_of (by positivity) fun _ => low (.of_nef ng rest), ← sub_nonneg]
  generalize thinOf k _ Q = t at t0; generalize hA : (A : ℝ)⁻¹ = α; generalize hB : (B : ℝ)⁻¹ = β
  have : 0 < α := by rw [← hA]; positivity
  have : 0 < β := by rw [← hB]; positivity
  ring_nf; positivity

variable [NeZero d]

end FormsAsCovers.Summit.Strong
