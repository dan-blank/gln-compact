import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.DirectImageCommutes
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Bracket
import GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Link
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset Fibres Grand.GradedComplexes Generic NumberField GenericFibreTheory.Rational
open Grand.Limit (Divisors IsConvex majorant_pos)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open MvPolynomial (supported rename)
variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} [NeZero d] [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'} {Y : X.Over} {ρ : P' → P}
  {H : (convex P).Convex} {z B : Deg H} {Z W V : P → ℝ} {η ε : ℝ}

theorem pulls_line : Summit.Exact.Pulls (Prod.fst : P × ℝ → P) := fun _ => Line.isConvex_fst

theorem flat_line : IsConvex (Prod.snd : P × ℝ → ℝ) ∧ IsConvex (-Prod.snd : P × ℝ → ℝ) := ⟨(Line.isConvex_snd 1).congr (by simp), (Line.isConvex_snd (-1)).congr (by simp)⟩

theorem units_line {n} {c : P → Grand.Chain n} (h : Tests.Flat.IsUnits c) : Tests.Flat.IsUnits fun x : P × ℝ => c x.1 := by
  obtain ⟨k, C, l⟩ := h.bound
  exact ⟨fun φ => Submodule.mem_sup_left ⟨_, h.unit φ, rfl⟩, k, C, fun φ x => (l φ x.1).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg x.2)) (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (l φ x.1)) (majorant_pos _)))⟩

section
variable {R : Type} [Ring R] [Algebra ℚ R] [BigLength R]

theorem has_tw {p} {E : (Y.all.axes H).Mod R} (am : IsAmple (Y.all.rich H) p) (k : (Generic.kind Y z B).Has p E) (g) : (Generic.kind Y z B).Has p ((tw _ R g).obj E) :=
  have l := loose_tw am k.loose g
  ⟨l.thick, fun _ m => Generic.kills_iff.1 (Tests.Mods.kills_twist_obj.2 (Generic.kills_iff.2 (k.kill _ m))), l.unit⟩

variable {Y' : X'.Over} {H' : (convex P').Convex} (e : Proper Y Y' ρ) (m : H.1 ∘ ρ ∈ Deg H') (κ : Ranks.Kind (Y'.all.deg H')) (h : Deg H) (p a : Deg H')

variable (η) in
structure Proper.Rounds (M : GrMod (Y'.all.deg H') (Spaces R)) (Q : (Y'.all.axes H').Mod R) : Prop where
  ample : IsAmple (Y'.all.rich H') p
  base : Dom (Y'.all.rich H') p (e.deg m h)
  twist : Dom (Y'.all.rich H') p a
  near : ∃ (Z : _) (u : Z ⟶ M) (v : Z ⟶ coh 0 Q), ∀ n ∈ Icc 1 (Generic.reach d), letI c := e.deg m (n • h) + a
    (κ.Inverts Z c ∧ κ.Inverts M c) ∧ isoError (u.app c) + isoError (v.app c) + Frame.irreg Q c ≤ η

end

section
variable {ι : Type} (D : Generic.Scale ι (Y.all.rich H)) {Y' : ι → X'.Over} {H' : ι → (convex P').Convex} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)]
  (e : ∀ i, Proper Y (Y' i) ρ) (m : ∀ i, H.1 ∘ ρ ∈ Deg (H' i)) {B : ι → Deg H} {p a : ∀ i, Deg (H' i)} {Q : ∀ i, ((Y' i).all.axes (H' i)).Mod (R i)}

variable (z B) in
abbrev kindAbove (i) := Generic.kind (Y' i) ((e i).deg (m i) z) ((e i).deg (m i) (B i))

variable (z B p Q) in
def DeepAbove : Prop := ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in D.𝒰, (kindAbove z e m B i).Has (p i) (Q i) ∧ (kindAbove z e m B i).gauge (p i) θ (Q i) ≤ ε

variable {D e m} (q : DeepAbove z D e m B p Q) (kind : ∀ i, D.κ i = Generic.kind Y z (B i)) (pz : 0 ≤ z.1) (pB : ∀ i, 0 ≤ (B i).1)
include q kind pz pB

theorem DeepAbove.cx (dom : ∀ᶠ i in D.𝒰, IsAmple ((Y' i).all.rich _) (p i) ∧ Dom ((Y' i).all.rich _) (p i) ((e i).deg (m i) (D.h i)) ∧ Dom ((Y' i).all.rich _) (p i) (a i)) :
    Ranks.IsDeep (L := fun i => D.stage (R i) i) D.𝒰 fun i => (e i).cx (m i) ((tw _ _ (a i)).obj (Q i)) := fun ε pos => by
  filter_upwards [q _ (div_pos pos (Proper.price_directImageConstant_pos (d := d) (d' := d'))), Ioc_mem_nhdsGT one_half_pos] with θ k o
  filter_upwards [k, dom] with i ⟨has, le⟩ ⟨am, x, y⟩
  rw [kind]
  exact ⟨(e i).has_cx (m i) pz (pB i) (D.ample i).nef am (has_tw am has _), ((e i).gauge_directImage_le (m i) (D.ample i).nef am.nef x y ⟨o.1.le, o.2⟩).trans ((le_div_iff₀' Proper.price_directImageConstant_pos).1 le)⟩

end

variable {n N : ℕ} [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero N] [NeZero n] {pr : P → Graph.Pair n} {f : Tests.Global.Lattices n N → ℝ} {σ : ℝ}
  (Φ : PullbackFormula Z pr f σ)

variable (z B) in
structure IsFiniteScale (ξ : Tests.Poly P) {ι : Type} (D : Generic.Scale ι (Y.all.rich H)) (b : ι → ℕ) (c : ℝ) : Prop where
  within : Φ.Within (Deg H)
  poly : ξ ∈ supported ℝ (Deg H)
  convex : IsConvex z.1
  nonneg : 0 ≤ z.1
  supportCondition : B.1 = Z
  kind (i : ι) : D.κ i = Generic.kind Y z (b i • B)
  ne : c ≠ 0
  sums (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] : Sums (R := R) Y z Φ.1 ξ (c * D.t ·)

end FormsAsCovers.Summit.Robustness.Link
