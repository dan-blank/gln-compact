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

theorem outer_apply : (outer U e).1 a = (equation M (a - e) a).range ⊔ U.1 a := by rw [equation, sub_sub_cancel, ← Submodule.map_top]; rfl

theorem le_inner : U ≤ inner U e := fun a => U.2 a _ _

theorem le_outer : U ≤ outer U e := le_sup_right

theorem bar_eq (a b) : bar U a b = ex ⊤ ((U.1 b).comap (equation M a b)) := by rw [← ex_map, Submodule.map_top, bar]

theorem bar_comp (l : a ≤ b) (k : b ≤ c) : bar U a c = ex (equation M a b).range ((U.1 c).comap (equation M b c)) := by
  rw [← ex_map, ← LinearMap.range_comp, equation_comp l k, bar]

abbrev row (a : Deg H) : ℝ := ex ⊤ (U.1 a)

theorem row_inner : row (inner U e) a = bar U a (a + e) := by rw [bar_eq, row, inner_apply]

theorem bar_inner (l : a ≤ b) (k : b ≤ b + e) : bar (inner U e) a b = bar U a (b + e) := by rw [bar_comp U l k, bar, inner_apply]

variable [HasLengths M]

theorem bar_le_left (a b) : bar U a b ≤ row U a := (bar_eq ..).trans_le (ex_mono le_rfl (U.2 ..))

theorem bar_le_right (a b) : bar U a b ≤ row U b := ex_mono le_top le_rfl

theorem bar_mono (l : a ≤ b) (k : b ≤ c) (m : c ≤ e) : bar U a e ≤ bar U b c :=
  (bar_comp U (l.trans k) m).trans_le (ex_mono (equation_comp (M := M) l k ▸ LinearMap.range_comp_le_range ..) (U.2 ..))

theorem le_bar (l : a ≤ b) (k : b ≤ c) : bar U a b + bar U b c ≤ bar U a c + row U b := by
  have le : U.1 b ≤ (U.1 c).comap (equation M b c) := U.2 ..
  rw [bar_comp U l k, bar_eq U b, bar, row, ex_eq' _ (U.1 b), ex_of_le le_top, ex_of_le le_top, ex_eq' _ (comap ..)]
  linarith [dim_submodule_mono (sup_le_sup_left le (equation M a b).range)]

def loss (a b : Deg H) : ℝ := row U a + row U b - 2 * bar U a b

def Onto (w x : Deg H) (δ : ℝ) : Prop := row U x ≤ bar U (x - w) x + δ

def Into (w x : Deg H) (δ : ℝ) : Prop := row U x ≤ bar U x (x + w) + δ

variable {U} in
theorem Onto.le (h : Onto U w b δ) (l : b - w ≤ a) (m : a ≤ b) (k : b ≤ c) : bar U b c ≤ bar U a c + δ := by
  unfold Onto at h; linarith [le_bar U m k, bar_mono U l m le_rfl]

variable {U} in
theorem Into.le (h : Into U w b δ) (m : a ≤ b) (k : b ≤ c) (l : c ≤ b + w) : bar U a b ≤ bar U a c + δ := by
  unfold Into at h; linarith [le_bar U m k, bar_mono U le_rfl k l]

structure Splits (z w x : Deg H) (δ : ℝ) : Prop where
  pos : 0 ≤ z
  nonneg : 0 ≤ w
  left : bar U (x - 2 • z - w) (x - z + w) ≤ bar U (x - 4 • z - 3 • w) (x + 4 • z + 3 • w) + δ
  right : bar U (x + z - w) (x + 2 • z + w) ≤ bar U (x - 4 • z - 3 • w) (x + 4 • z + 3 • w) + δ

def around (z w x : Deg H) : Set (Deg H) := .Icc (x - z - w) (x + z + w)

namespace Splits

variable {U} (h : Splits U z w x δ) {η : ℝ}
include h

local notation "𝐉" => inner U (3 • z + 2 • w)
local notation "𝐍" => outer U (3 • z + 2 • w)

theorem le_bar (m : a ∈ around z w x) (n : b ∈ around z w x) (l : a ≤ b) : bar U (x - 4 • z - 3 • w) (x + 4 • z + 3 • w) ≤ bar 𝐉 (a - (3 • z + 2 • w)) b := by
  obtain ⟨p, q, -, -⟩ := h
  rw [bar_inner U (by places [p, q, l]) (by places [p, q])]
  exact bar_mono U (by places [m.1]) (by places [p, q, l]) (by places [n.2])

theorem row_le (m : a ∈ around z w x) (o : Onto U (4 • w) a η) : row 𝐉 a ≤ bar U (x - 4 • z - 3 • w) (x + 4 • z + 3 • w) + (δ + η) := by
  obtain ⟨p, q, -, r⟩ := h
  have := o.le (a := a - 2 • w) (c := a + (3 • z + 2 • w)) (by places [q]) (by places [q]) (by places [p, q])
  have := bar_mono U (a := a - 2 • w) (b := x + z - w) (c := x + 2 • z + w) (e := a + (3 • z + 2 • w)) (by places [m.2]) (by places [p, q]) (by places [m.1])
  rw [row_inner]; linarith

theorem compl (m : a ∈ around z w x) (o : Onto U (4 • w) a η) (i : Into U (4 • w) a η) : row (𝐉 ⊔ 𝐍) a ≤ δ + η ∧ ex ((𝐉 ⊓ 𝐍).1 a) (U.1 a) ≤ δ + η := by
  have s := h.le_bar m m le_rfl
  have r := h.row_le m o
  obtain ⟨p, q, l, -⟩ := h
  have := i.le (a := a - (3 • z + 2 • w)) (c := a + 2 • w) (by places [p, q]) (by places [q]) (by places [q])
  have := bar_mono U (a := a - (3 • z + 2 • w)) (b := x - 2 • z - w) (c := x - z + w) (e := a + 2 • w) (by places [m.2]) (by places [p, q]) (by places [m.1])
  have b : bar U (a - (3 • z + 2 • w)) a = ex ((𝐍).1 a) (U.1 a) := by rw [bar, outer_apply, ex_eq', ex_of_le le_sup_right]
  have c : bar 𝐉 (a - (3 • z + 2 • w)) a = ex ((𝐍).1 a) ((𝐉).1 a) := by
    rw [bar, outer_apply, ex_eq', ex_eq' (_ ⊔ _) ((𝐉).1 a), sup_assoc, sup_of_le_right (le_inner U a)]
  rw [ex_of_le (le_outer U a)] at b
  rw [row, ex_of_le le_top] at r
  change ex ⊤ ((𝐉).1 a ⊔ (𝐍).1 a) ≤ _ ∧ ex ((𝐉).1 a ⊓ (𝐍).1 a) _ ≤ _
  rw [ex_of_le le_top, ex_of_le (le_inf (le_inner U a) (le_outer U a)), sup_comm, inf_comm]
  constructor <;> linarith [ex_eq ((𝐍).1 a) ((𝐉).1 a), ex_eq' ((𝐍).1 a) ((𝐉).1 a)]

end Splits

end FormsAsCovers.Summit.Prime.Split
