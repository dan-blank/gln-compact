import GaussianModel.FormsAsCovers.QuantitativeTransport.Descent.Chain
import GaussianModel.FormsAsCovers.QuantitativeTransport.Descent.GeometricSequence

noncomputable section
namespace FormsAsCovers.Rate.Fast
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {P : Pencil D} {E F N X Q M : D} {φ γ w q c ω m η a b A B : ℝ} {Z : ℕ → D} {p y z n : ℕ} {St : D → Prop} {g τ : D → ℝ}

variable (σ P) in
inductive Made (φ : ℝ) (X : D) : ℕ → D → Prop
  | base : Made φ X 0 X
  | zero : Made φ X 0 0
  | iso {k l A B} : Made φ X k A → (A ≅ B) → k ≤ l → Made φ X l B
  | sum {k A B} : Made φ X k A → Made φ X k B → Made φ X (k + 1) (A ⊞ B)
  | sub {k A E B} : Made φ X k E → IsExt A E B → σ.below φ A → σ.above (φ - π / 2) B → Made φ X (k + 1) A
  | quot {k A E B} : Made φ X k A → Made φ X k E → IsExt A E B → σ.below φ A → Made φ X (k + 1) B
  | hi {k E} (θ) : Made φ X k E → θ ≤ φ → Made φ X (k + 1) (σ.hi θ E)
  | up {k E} : Made φ X k E → σ.below φ E → Made φ X (k + 1) (P.tw 1 E)

theorem Made.mono (h : Made σ P φ X y E) (l : y ≤ z := by omega) : Made σ P φ X z E := h.iso (.refl _) l

theorem Made.tw (h : Made σ P φ X z E) (t : P.Gentle σ) (b : σ.below φ E) (y : ℕ) : Made σ P φ X (z + y) (P.tw y E) := by
  induction y with
  | zero => exact h.iso (P.zero E).symm le_rfl
  | succ y ih => exact (ih.up (t.below_tw y b)).iso (P.add rfl E) le_rfl

variable (σ) in
structure Good (φ : ℝ) (St : D → Prop) (g : D → ℝ) (ω : ℝ) (E : D) : Prop where
  mem : St E
  below : σ.below φ E
  gauge : g E ≤ ω
  low : low σ (φ - 2 * π / 3) E ≤ ω

variable (σ P) in
def OnFibres (τ : D → ℝ) (B : ℝ) : Prop := ∀ V ψ, ∃ᶠ j in atTop, |τ (σ.hi ψ (P.fib j V))| ≤ B * σ.mass (P.fib j V)

variable (σ P) in
structure Small (g : D → ℝ) (w q γ ω m : ℝ) (p n : ℕ) (N : D) : Prop where
  vert : P.vert σ N < γ
  gauge : g N ≤ ω
  mass : σ.mass N ≤ m
  le_ω : n * γ ≤ ω
  le_m : n * γ ≤ m
  narrow : w * m ≤ ω
  short : q ≤ w * p

theorem Small.pos (s : Small σ P g w q γ ω m p n N) : 0 < γ := ((P.isSemi σ).nonneg N).trans_lt s.vert

theorem Small.slack (s : Small σ P g w q γ ω m p n N) (l : y ≤ n) : 0 ≤ y * γ ∧ y * γ ≤ n * γ ∧ n * γ ≤ ω ∧ n * γ ≤ m :=
  have := s.pos; ⟨by positivity, by gcongr, s.le_ω, s.le_m⟩

theorem Small.powers (s : Small σ P g w q γ ω m p n N) (l : 1 ≤ c) : 0 ≤ ω ∧ ω ≤ c * ω ∧ c * ω ≤ c ^ 2 * ω ∧ c ^ 2 * ω ≤ c ^ 3 * ω := by
  have : 0 ≤ ω := by linarith [s.slack le_rfl]
  exact ⟨this, le_mul_of_one_le_left this l, by gcongr; nlinarith, by gcongr <;> simp [l]⟩

variable (G : IsGauge σ P g w q c) (s : Small σ P g w q γ ω m p n N) (st : Made σ P φ M 3 N)

include G s in
theorem Small.gauge_tw (l : y ≤ n) : g (P.tw y N) ≤ 2 * (c * ω) := by
  have := zero_le_one.trans G.one_le
  have : y * c * P.vert σ N ≤ c * ω := by grw [s.vert.le, ← s.le_ω, ← (s.slack l).2.1]; linarith
  linarith [G.tw y N, s.gauge, s.powers G.one_le]

include G s st in
theorem Small.good (t : P.Gentle σ) (b : σ.Between (φ - π / 6) φ N) (l : y ≤ n) : Good σ φ (Made σ P φ M (2 * n + 7)) g (10 ^ 6 * (c ^ 3 * ω)) (P.tw y N) := by
  have := s.powers G.one_le
  refine ⟨(st.tw t b.below y).mono, t.below_tw y b.below, by linarith [s.gauge_tw G l], ?_⟩
  grw [P.low_tw y N (φ - 2 * π / 3) (φ - π / 6), low_eq_zero b.above _ le_rfl, s.vert.le]; linarith [s.slack l]

namespace Chain
variable (h : Chain σ P φ N Q Z)

set_option quotPrecheck false
local notation "ρ" y:max => σ.proj φ (P.tw (y : ℕ) (Z y))
local notation "ι" y:max => σ.proj (φ - π / 2) (P.tw (y : ℕ) (Z y))
local notation "ρ'" y:max => P.slope (σ.proj φ) (Z y)
local notation "ι'" y:max => P.slope (σ.proj (φ - π / 2)) (Z y)

include h s in
theorem sizes (l : y ≤ n) : 0 ≤ ρ y - y * ρ' y ∧ -(3 * m) ≤ y * ρ' y ∧ ρ y ≤ 2 * m ∧ σ.mass (P.tw y (Z y)) ≤ 200000 * m := by
  have := h.bounds s.vert.le y
  have := s.slack l
  have k := (h.concave y.zero_le).1
  rw [Nat.cast_zero (R := ℝ)] at k
  exact ⟨by linarith [h.start], by linarith [mul_le_mul_of_nonneg_left (h.slopes s.vert y).1 y.cast_nonneg], by linarith [s.mass],
    by linarith [s.mass, mass_le_proj (h.below y), Shear.proj_le_mass σ (φ - π / 2) N]⟩

include h s in
theorem fibres_le {d : ℝ} (d0 : 0 ≤ d) (k : d ≤ y) (l : y ≤ n) (t : d * ι' y ≤ 300 * m) : d * (ρ' y + 7 * ι' y + 1296 * γ) ≤ 4000 * m := by
  have := mul_le_mul_of_nonneg_right k (show 0 ≤ ρ' y + 1296 * γ by linarith [h.slopes s.vert y, s.pos])
  linarith [h.sizes s l, s.slack l]

include h st in
theorem made (l : y ≤ n) : Made σ P φ M (n + 4) (P.tw y (Z y)) :=
  let ⟨_, u, b, _⟩ := h.exists_quot y; ((st.tw h.gentle h.narrow.below y).sub u (h.below y) b.above).mono

include h s G st

theorem good (k : p ≤ y) (l : y ≤ n) (t : p * ι' y ≤ 300 * m) :
    Good σ φ (Made σ P φ M (2 * n + 7)) g (10 ^ 6 * (c ^ 3 * ω)) (P.tw y (Z y)) ∧ g (P.tw y (Z y)) ≤ 210000 * (c ^ 2 * ω) ∧ q * P.vert σ (Z y) ≤ 4000 * ω := by
  obtain ⟨H, u, b, -⟩ := h.exists_quot y
  have w0 := G.w_nonneg
  have c0 := zero_le_one.trans G.one_le
  have := (P.isSemi σ).nonneg (Z y)
  have := s.powers G.one_le
  have v : q * P.vert σ (Z y) ≤ 4000 * ω := by
    grw [s.short, mul_assoc, (h.slopes s.vert y).2.2, h.fibres_le s p.cast_nonneg (Nat.cast_le.2 k) l t]; linarith [s.narrow]
  have : g (P.tw y (Z y)) ≤ 210000 * (c ^ 2 * ω) := by
    grw [G.cut u (h.below y).mono b.above, s.gauge_tw G l, P.vert_tw, v, (h.sizes s l).2.2.2, mul_left_comm w, s.narrow]; linarith
  exact ⟨⟨(h.made st l).mono, h.below y, by linarith, by linarith [h.bounds s.vert.le y, s.slack l]⟩, this, v⟩

variable (add : TriAdditive τ) (fib : OnFibres σ P τ B) (a0 : 0 ≤ a) (B0 : 0 ≤ B)
  (next : ∀ {X Y C}, IsExt X Y C → Good σ φ (Made σ P φ M (2 * n + 7)) g (10 ^ 6 * (c ^ 3 * ω)) X → Good σ φ (Made σ P φ M (2 * n + 7)) g (10 ^ 6 * (c ^ 3 * ω)) Y → |τ C| ≤ a * σ.mass C + b)
include add fib a0 B0 next

end Chain

end FormsAsCovers.Rate.Fast
