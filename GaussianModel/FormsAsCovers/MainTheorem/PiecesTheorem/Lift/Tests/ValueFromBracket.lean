import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.ReadingUniformModulus
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.GroundFieldTest

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Generic Robustness.Ranks
open Transport.Frame (rowModuleFunctor)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (groundMap)

section

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} {A : Rich 𝔸}
  [Ring R] [Algebra ℚ R] [BigLength R] {κ : Kind 𝒜} {h : G} {V : GrMod 𝒜 (ModuleCat.{0} R)} {η v w e f : ℝ} {s t : 𝔸.Mod R → ℝ}

theorem RoundingTestNear.add (k : RoundingTestNear κ h V s η v e) (l : RoundingTestNear κ h V t η w f) : RoundingTestNear κ h V (s + t) η (v + w) (e + f) := fun _ _ x y => by
  grw [Pi.add_apply, add_sub_add_comm, abs_add_le, k x y, l x y]

theorem RoundingTestNear.mul (k : RoundingTestNear κ h V t η v e) (c : ℝ) : RoundingTestNear κ h V (c * t ·) η (c * v) (|c| * e) := fun _ _ x y => by grw [← mul_sub, abs_mul, k x y]

theorem RoundingTestNear.sum {ι : Type} [Fintype ι] {t : ι → 𝔸.Mod R → ℝ} {v e : ι → ℝ} (k : ∀ i, RoundingTestNear κ h V (t i) η (v i) (e i)) : RoundingTestNear κ h V (∑ i, t i ·) η (∑ i, v i) (∑ i, e i) := fun _ _ x y => by
  grw [← Finset.sum_sub_distrib, Finset.abs_sum_le_sum_abs]; exact Finset.sum_le_sum fun i _ => k i x y

theorem IsUnitTest.roundingTestNear_of_isNear [HasStandard 𝔸] {t} (k : IsUnitTest A κ h t) (moves : Rate.Moves 𝒜 .univ) (am : IsAmple A h) (small : κ.Small A ((reach r : ℝ)⁻¹ • h)) (pos : 0 < η) {M Q}
    (onto : IsOnto V κ h (reach r)) (cast : Casts V ((rowModuleFunctor _ _).obj M) κ h (reach r) η) (near : Generic.IsNear κ h (reach r) M Q η) (le : |t Q - v| ≤ e) :
    RoundingTestNear κ h V (t ·) η v ((Scale.slack r + 1) * η + e) := fun _ _ x y => (abs_sub_le _ _ _).trans <| add_le_add (by
  simpa using k.agree (n := 1) (V' := V) moves am small le_rfl pos onto ⟨cast.1, ⟨fun _ => 𝟙 _, by simp⟩, fun _ _ => (by simp [error, two_mul] : _ = (0 : ℝ)).trans_le pos.le⟩
    (fun _ => cast.1) (fun _ _ _ _ => one_mul _) cast near x y) le

end

variable (d : ℕ) [NeZero d]

set_option maxHeartbeats 1600000 in
theorem value_of_near_module {N K : ℕ} [NeZero N] {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {D : Generic.Scale ℕ (Y.all.rich H)} {R L : ℕ → Type} [∀ m, Ring (R m)]
    [∀ m, Algebra ℚ (R m)] [∀ m, BigLength (R m)] [∀ m, Ring (L m)] [∀ m, Algebra ℚ (L m)] [∀ m, BigLength (L m)] {M : Generic.Weak N D.𝒰 fun m => D.stage (R m) m} (ρ : M.FiniteModuleReading K)
    (wide : reach d ≤ K) {S T : M.Parts} {V : ∀ m, GrMod (Y.all.deg H) (ModuleCat.{0} (R m))} {U : ∀ m, GrMod (Y.all.deg H) (ModuleCat.{0} (L m))} {η v e κ : ℝ}
    (reg : M.Steady S ∧ M.Steady T ∧ M.KoszulHomologyLE T S η) (pos : 0 < η ∧ 0 < κ) (unit : ∀ m, IsUnitTest (Y.all.rich H) (D.κ m) (D.h m) fun _ _ _ _ E => D.t E / κ)
    (near : ∀ᶠ m in D.𝒰, Casts ((T m).mod (S m)) (V m) (D.κ m) (D.h m) (reach d) (N * η) ∧ IsOnto ((T m).mod (S m)) (D.κ m) (D.h m) (reach d) ∧
      ∀ a ∈ window (D.κ m) (D.h m) (reach d), elen ((V m).obj a) ≠ ⊤)
    (same : ∀ m {α β : Type} [Fintype α] [Fintype β] (a : α → window (D.κ m) (D.h m) (reach d)) (b : β → window (D.κ m) (D.h m) (reach d)) (s : α → β → Y.all.Alg H),
      (∀ i j, s i j ∈ Y.all.deg H (b j - a i)) → Grand.ParametrisedFamilies.gauge _ (matrix (V m) (a · |>.1) (b · |>.1) s).range ⊥ = Grand.ParametrisedFamilies.gauge _ (matrix (U m) (a · |>.1) (b · |>.1) s).range ⊥)
    (le : |D.bracket (R := R) 1 (ρ.mod T S) - v| ≤ e) :
    ∀ᶠ m in D.𝒰, RoundingTestNear (D.κ m) (D.h m) (U m) (D.t ·) (N * η) v (κ * ((Scale.slack d + 1) * (N * η)) + (5 * reach d ^ 2 * N + 1) * η + e) := by
  obtain ⟨η0, κ0⟩ := pos; have := NeZero.pos N
  obtain ⟨E, deep, rounds⟩ := ρ.less wide reg.1 reg.2.1 η0 reg.2.2
  filter_upwards [rounds, near, Generic.abs_rank_sub (D.extends_bracket R 1) deep (rounds.mono fun _ => And.right) η0] with m ⟨cast, round⟩ near close _ Q x y
  have key := (unit m).agree (n := 1) D.moves (D.ample m) (D.small m) le_rfl (by positivity) near.2.1 near.1 near.2.2
    (fun a b s k => (one_mul _).trans (same m a b s k)) x y cast round
  simp only [NNReal.coe_one, one_mul, mul_one, ← sub_div, abs_div, abs_of_pos κ0, div_le_iff₀' κ0] at key
  simp only [Units.val_one, Int.cast_one, one_mul] at close
  rw [abs_le] at key close le ⊢
  constructor <;> linarith! only [key.1, key.2, close.1, close.2, le.1, le.2, show 0 ≤ (reach d : ℝ) ^ 2 * N * η by positivity]

end FormsAsCovers.Summit.Prime.Lift
