import GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.Basic
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.BarEndpoints

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Split

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule Filter Products Products.Rough
open Grand.Limit (Divisors IsConvex)

variable {P K : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (U : GradedSubmodules M) {a b c e x z w : Deg H} {δ : ℝ}

macro "places" "[" hs:term,* "]" : tactic =>
  `(tactic| (intro p; $[have := (Pi.le_def.1 (Subtype.coe_le_coe.2 $hs)) p];*; simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower, Submodule.coe_zero, Submodule.coe_neg, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply] at *; (try simp only [nsmul_eq_mul, zsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at *); linarith))

variable (M) in
abbrev equation (a b : Deg H) : M.obj a →ₗ[Kᵐᵒᵖ] M.obj b := (M.act a b (Y.all.of (b - a) 1)).hom

theorem equation_comp (l : a ≤ b) (k : b ≤ c) : equation M b c ∘ₗ equation M a b = equation M a c := LinearMap.ext fun v =>
  (act_act (Tests.Filtration.of_mem (b - a) _) (add_sub_cancel ..) _ v).trans <| by
    rw [← Tests.Filtration.of_mul (Y.all.one (sub_nonneg.2 k)) (Y.all.one (sub_nonneg.2 l)) (sub_add_sub_cancel c b a), mul_one]

def bar (a b : Deg H) : ℝ := ex (equation M a b).range (U.1 b)

variable (M) in
abbrev times (e : Deg H) : Shifted M e := .central M e (Y.all.cen e 1)

def inner (e : Deg H) : GradedSubmodules M := (times M e).comap U

def outer (e : Deg H) : GradedSubmodules M := (times M e).map ⊤ ⊔ U

theorem inner_apply : (inner U e).1 a = (U.1 (a + e)).comap (equation M a (a + e)) := by rw [equation, add_sub_cancel_left]; rfl

theorem bar_eq (a b) : bar U a b = ex ⊤ ((U.1 b).comap (equation M a b)) := by rw [← ex_map, Submodule.map_top, bar]

theorem bar_comp (l : a ≤ b) (k : b ≤ c) : bar U a c = ex (equation M a b).range ((U.1 c).comap (equation M b c)) := by
  rw [← ex_map, ← LinearMap.range_comp, equation_comp l k, bar]

abbrev row (a : Deg H) : ℝ := ex ⊤ (U.1 a)

theorem row_inner : row (inner U e) a = bar U a (a + e) := by rw [bar_eq, row, inner_apply]

variable [HasLengths M]

theorem bar_le_left (a b) : bar U a b ≤ row U a := (bar_eq ..).trans_le (ex_mono le_rfl (U.2 ..))

theorem bar_le_right (a b) : bar U a b ≤ row U b := ex_mono le_top le_rfl

theorem bar_mono (l : a ≤ b) (k : b ≤ c) (m : c ≤ e) : bar U a e ≤ bar U b c :=
  (bar_comp U (l.trans k) m).trans_le (ex_mono (equation_comp (M := M) l k ▸ LinearMap.range_comp_le_range ..) (U.2 ..))

def loss (a b : Deg H) : ℝ := row U a + row U b - 2 * bar U a b

structure Splits (z w x : Deg H) (δ : ℝ) : Prop where
  pos : 0 ≤ z
  nonneg : 0 ≤ w
  left : bar U (x - 2 • z - w) (x - z + w) ≤ bar U (x - 4 • z - 3 • w) (x + 4 • z + 3 • w) + δ
  right : bar U (x + z - w) (x + 2 • z + w) ≤ bar U (x - 4 • z - 3 • w) (x + 4 • z + 3 • w) + δ

namespace Splits

variable {U} (h : Splits U z w x δ) {η : ℝ}
include h

local notation "𝐉" => inner U (3 • z + 2 • w)
local notation "𝐍" => outer U (3 • z + 2 • w)

end Splits

end FormsAsCovers.Summit.Prime.Split
