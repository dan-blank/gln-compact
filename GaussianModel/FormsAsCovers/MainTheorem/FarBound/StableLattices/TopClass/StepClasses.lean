import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.PairedTopParts

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Steady
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Filter _root_.FormsAsCovers.Summit.Far.Line
open GaussianFoundations.Laurent (OpField)
open Grand.Limit (Divisors IsConvex)
open Grand.GradedComplexes (Kills)
open Lift (Frac numbers huge)
open _root_.FormsAsCovers.Summit.Far.Scales (Band LinePolynomialData strict)
open _root_.FormsAsCovers.Summit.Far.Global (middle tips)
open FormsAsCovers.Bound.Flat (Values)
open Cone (steps)
open scoped Grand.GradedComplexes NNReal

variable {P P' ι K Φ E V : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Fintype V] {d d' N n w : ℕ} [NeZero d'] {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Line.Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  [Grand.Variety.Serves K Φ] {Λ D : Degrees K Φ} [AddCommGroup E] [Module ℚ E] [Countable E] {b : Band P'} {k : List (LinePolynomialData d' b)} {t : ℚ} {a R B C : ℝ}

local notation "𝐀" => X'.self.all.rich H'

variable {W : Global.Walls f k} {deg : V → Deg H} {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (σ : Scalars f E F.act) {T : Strip σ.Ω} (L : Levels f.lines H H')

theorem HasTopClasses.eventually (h : HasTopClasses W T σ.ord H' C R B) (C0 : 0 ≤ C) (big : huge d' ≤ N) (above : IsConvex ((R / 2) • L.h.1 - W.U.1)) {c : ℝ} (pos : 0 < c) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ w : ℕ in atTop, ∀ o, letI side : ℕ := steps n ^ 6 * (o + 1); (side : ℝ) ∈ Set.Icc (c * w) (n ^ p * w) →
      Nonempty (Top N n w side (C * w / 16 ^ n) R B W σ T L) ∧ steps n ^ 20 * (4 * N * ⌈C * w / 16 ^ n⌉₊) ≤ o := by
  filter_upwards [h σ rfl L rfl big (Transport.Frame.moves X'.self H') above p, eventually_window N C0 pos] with n tops room
  filter_upwards [room, eventually_gt_atTop 0] with w room w0 o mem
  refine ⟨tops w w0 _ ⟨by positivity, (Rat.cast_natCast _).trans_le mem.2⟩, ?_⟩
  have le : steps n ^ 26 * (4 * N * ⌈C * w / 16 ^ n⌉₊ + 2) ≤ steps n ^ 6 * (o + 1) := mod_cast room.trans mem.1
  rw [pow_add _ 6 20, mul_assoc] at le
  linarith only [Nat.le_of_mul_le_mul_left le (pow_pos (NeZero.pos _) _), pow_pos (NeZero.pos (steps n)) 20]

theorem eventually_light (W : Global.Walls f k) (B a : ℝ) : ∀ᶠ s : ℝ in nhds 0, ∀ n : ℕ,
    huge d' * (|s * (4 ^ n) ^ k.length| * (B / (4 ^ n) ^ Fintype.card ι * cost d' 1) + |huge d' * (|s| * a)| * huge d') ≤ 1 :=
  ((Continuous.tendsto' (f := fun s : ℝ => huge d' * (|s| * (B * cost d' 1) + |huge d' * (|s| * a)| * huge d')) (by fun_prop) 0 0 (by simp)).eventually_le_const one_pos).mono fun s l n =>
    le_of_eq_of_le (by rw [W.card, abs_mul s, abs_of_nonneg (a := (4 ^ n : ℝ) ^ _) (by simp)]; field_simp) l

end FormsAsCovers.Summit.Far.Steady
