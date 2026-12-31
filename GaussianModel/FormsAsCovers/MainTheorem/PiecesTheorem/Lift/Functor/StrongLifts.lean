import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.LevelInequality
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.GroundFieldTest
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.SemistableSolutions
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.WeakModules
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.SubquotientBrackets

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Finset Tests.Filtration
open GaussianFoundations.Laurent (Op OpField)
open QuaternionForms (Rk)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Generic (kind reach)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (groundMap ground_mem isProper_ground)

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P ρ : Type} [Divisors P] {d K N : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ]
  {deg : ρ → Deg H} {R : Inner Y H A} {split : B.SplitsAt tripleUltrafilter} {F : R.Folding deg} {p : R.Poles split} {z W Φ g a h v₀ : Deg H}

theorem _root_.FormsAsCovers.Summit.Generic.IsBounded.unit {t L} (le : Generic.IsBounded Y z W t L) (natural : ∀ (b : ℕ) ⦃h⦄, IsAmple (Y.all.rich H) h → Generic.IsNatural (Y.all.rich H) (kind Y z (b • W)) h t)
    (am : IsAmple (Y.all.rich H) h) : ∀ᶠ L : ℝ in atTop, ∀ (b : ℕ) g, g - h ∈ (Y.all.rich H).nef → IsUnitTest (Y.all.rich H) (kind Y z (b • W)) g fun _ _ _ _ E => t E / L := by
  obtain ⟨K, dom, K0⟩ := ((am.eventually (Y.all.axes H).h).and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (|L| * cost d K)] with C pos big b g more
  have ample := Split.ample_of am more
  refine ⟨by simpa only [div_eq_inv_mul] using (natural b ample).smul (inv_pos.2 pos), fun {R} _ _ _ E has => ?_⟩
  have := size_nonneg g E
  grw [abs_div, abs_of_pos pos, div_le_iff₀' pos, ← big, mul_assoc, le b ample R E has, ← size_polar]
  exact mul_le_mul (le_abs_self _) (size_le ample.nef (dom.mono (Split.nef_of ((Y.all.rich H).nef.smul_mem K0 more))) E) (size_nonneg ..) (abs_nonneg _)

namespace Setting.Lifted

variable [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {S : Setting p z W Φ g N} {t : Generic.Test (X.self.all.axes H)} {ε C δ : ℝ} {o T q : ℕ} {c c' : B.Cell tripleUltrafilter}
  {Z : CountableRowsSections (Deg H) (X.self.all.Alg H) → Bool → c'.Sub} (L : S.Lifted F t ε o T q K C c c' Z)

local notation "late" => hyperfilter ℕ

theorem map_act_row_le_four_mul (n) (i) (cv : Cvx a.1) {σ} (mem : σ ∈ Y.all.sec a) (pos : 0 < δ)
    (k : ∀ s, NearlyAnnihilatesKer (steps d s • g + deg i) (steps d s • g + (deg i + a)) σ S.π δ) : ∀ᶠ m : ℕ in late,
      Rk (((L.U n m true).row (deg i)).map ((R.module split c' m).act (deg i) (deg i + a) (Y.all.of a σ)).hom)
        ((L.U n m false).row _) ≤ .ofReal (4 * δ) := by
  have j : Joins (Y := Y) (deg i) (deg i + a) fun _ => σ := ⟨F.isConvex i, (F.isConvex i).add cv, fun _ => Model.Over.mem_step mem _⟩
  refine (L.dies n i j pos k).mono fun m k => ?_
  have eq : (R.module split c' m).act (deg i) (deg i + a) (Y.all.of (deg i + a - deg i) σ) = _ := (R.cone split c' m).mul_eq (j.3 0)
  conv_lhs at eq => rw [add_sub_cancel_left]
  rw [eq]; exact k

end Setting.Lifted

end FormsAsCovers.Summit.Prime.Lift
