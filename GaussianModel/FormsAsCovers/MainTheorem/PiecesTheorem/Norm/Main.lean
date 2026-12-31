import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.QuotientRoundings
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.TwistInvariantDensity
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.LargeTwists
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.SmallSection

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit
open Grand.Limit Filter Topology Products Products.Lat Strong RamanujanBound RamanujanBound.Axes
open Transport (Dom cost cost_twist_constant_pos Test injective lossAt)
open Products.Generic (Site)
open Products.Rough (shift ex)
open Products.Rough.Remote (Agrees)

section
variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {𝒯 : Deg H → Set (Test H)} {K : ℝ} {F : Lat.Frame ι X H} {W : Lat.Stage F}

namespace Strong

variable (X 𝒯 K) in
def corners (h : Deg H) : Set (Test H) := {t | ∃ τ ∈ 𝒯 h, ∃ e, Dom (X.self.all.rich H) (K • h) e ∧ t = τ ∘ₗ Products.Rough.shift e}

theorem Grows.corners (g : Grows 𝒯) (K0 : 0 ≤ K) : Grows (corners X 𝒯 K) := fun h h' c _ ⟨τ, m, e, dom, eq⟩ =>
  ⟨τ, g c m, e, dom.mono (smul_sub K h' h ▸ (X.self.all.rich H).nef.smul_mem (x := h' - h) K0 c), eq⟩

theorem HasNorm.corners {U 𝒟 b a} (norm : HasNorm X 𝒯 U 𝒟 b a) (a0 : 0 ≤ a) (K) : HasNorm X (corners X 𝒯 K) U 𝒟 b (a * cost d K) := fun r r0 ω pos ε ε0 => by
  have := cost_twist_constant_pos d K
  filter_upwards [norm r r0 pos _ (div_pos ε0 this)] with ζ le
  filter_upwards [le]
  rintro N le Y R _ _ _ E h m o has s on _ ⟨τ, admits, e, (dom : Dom (Y.all.rich H) _ _), rfl⟩
  have nef := o.nef (Y := Y)
  replace le := le (E := (Shear.tw _ _ e).obj E) (m := cost d K * m) o has ⟨thick_iff.2 (squeeze_zero (fun _ => Transport.thin_nonneg ..) (fun _ => Transport.thin_tw nef dom ..)
    (by simpa using (thick_iff.1 s.1).const_mul (cost d K))), by grw [Transport.size_tw nef dom, s.2], fun η p z θ i => by grw [Transport.thin_tw nef dom, s.3 η p z θ i, mul_left_comm]⟩
    (fun D i => (on D i).imp fun _ => .imp_right Tests.Mods.kills_twist_obj.2) τ admits
  grw [Transport.size_tw nef dom, show _ = Products.Rough.shift e E.obj.chi from funext (Transport.Frame.chi_shift E e)] at le
  exact le.trans_eq (by field_simp)

theorem eventually_lossAt (S : Site W) {κ δ : ℝ} (κ0 : 0 < κ) (δ0 : 0 < δ) (μ : ℝ) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ ⦃n⦄ ⦃Q : (W.Y n).Cx H⦄ ⦃g s⦄, Rough.IsTame (F.deg 1 n) κ (μ * W.unit n) Q →
    Dom ((W.Y n).all.rich H) (θ • F.deg 1 n) g → s ∈ injective (W.Y n) H → s ∈ (W.Y n).all.deg H g → ∀ i, lossAt (F.deg (S.far i) n) (F.deg (S.far i) n + g) s Q ≤ δ * S.unit n i := by
  obtain ⟨L, dom⟩ := ([S.g, S.g + S.L.up 1, S.g + Dir.slow.by 1, S.g + S.L.up 1 + Dir.slow.by 1].finite_toSet.eventually_all.2 fun g _ =>
    eventually_all.2 fun i => eventually_ge_atTop (g i : ℝ)).exists
  have := cost_twist_constant_pos d L; have := cost_twist_constant_pos d 1
  filter_upwards [Ioc_mem_nhdsGT one_half_pos, (((Real.continuous_rpow_const κ0.le).continuousWithinAt (x := 0)).tendsto.const_mul (16 * cost d L * (1 + cost d 1) * μ)).eventually_le_const
    (u := δ) (by simpa [κ0.ne'])] with θ m le n Q g s tame narrow inj mem i
  have u0 := W.pos n
  have near (e) (k : e ∈ [S.g, S.g + S.L.up 1, S.g + Dir.slow.by 1, S.g + S.L.up 1 + Dir.slow.by 1]) : lossAt (F.deg e n) (F.deg e n + g) s Q ≤ δ / 16 * W.unit n := by
    grw [lossAt_le (nef_deg 1 n) (dom_deg (K := L) (by simpa using dom e k) n), Transport.loss_le_thin inj mem, Robustness.Hodge.thin_le_thinAt (nef_deg 1 n) narrow m.2,
      show Transport.thinAt _ θ Q ≤ _ from (le_add_of_nonneg_right (mul_nonneg m.1.le (Transport.size_nonneg ..))).trans (tame θ ⟨m.1, by linarith only [m.2]⟩), ← le]
    linarith only
  have linear {u} (p : IsLeg (W.Y n) u) : Strong.IsLinear (fun a => lossAt a (a + g) s Q) u := by
    simpa only [Transport.lossAt_tw, zero_add, add_comm g] using p.isPencil.isLinear (Transport.isSize_lossAt 0 g s) Q
  have key := (linear (u := F.deg (S.L.up 1) n) (isLeg_deg W n _).1).square (linear (isLeg_deg W n 1).2) (F.deg S.g n) (2 ^ i) (2 ^ i)
  simp only [← (deg_legs S _ n).1, ← (deg_legs S _ n).2, ← Lat.Frame.deg_add] at key
  grw [Site.far, one_mul, Nat.cast_one, one_mul, ← Nat.cast_two (R := ℚ≥0), ← Nat.cast_pow, key, near _ (by simp), near _ (by simp), near _ (by simp), near _ (by simp), Site.unit,
    show (4 : ℝ) ^ i = 2 ^ i * 2 ^ i by rw [← mul_pow]; norm_num, ← sq, show ((2 ^ i : ℕ) + 1 : ℝ) ≤ 2 * 2 ^ i by push_cast; linarith only [one_le_pow₀ (n := i) (one_le_two (α := ℝ))]]
  linarith only

structure Pairing [NeZero d] (S : Site W) (n : ι) (h : Deg H) (v : ℕ × ℕ) (K κ μ x : ℝ) (ω : ℝ → ℝ) where
  (l o : Deg H)
  long : h + v.1 • F.deg (S.L.up 1) n + v.2 • F.deg (Dir.slow.by 1) n = l
  ne : l ≠ 0
  near : Dom ((W.Y n).all.rich H) (K • l) o
  E : (W.Y n).Cx H
  thick : Transport.IsThick E
  tame : Rough.IsTame (F.deg 1 n) κ (μ * W.unit n) E
  π : W.M n ⟶ Transport.Frame.rowsOf E
  Z : GradedSubmodules (W.M n)
  agrees : ∀ m ∈ Finset.Icc 1 (Summit.Generic.reach d), Agrees π (m • l + (F.deg S.g n + o)) (Z.1 _) (x * (v.1 * v.2 * W.unit n))
  R : Type
  [ring : Ring R]
  [algebra : Algebra ℚ R]
  [big : BigLength R]
  E' : ((W.Y n).all.axes H).Mod R
  V : GrMod ((W.Y n).all.deg H) (ModuleCat.{0} R)
  deep : ∀ θ ∈ Set.Ioc 0 1, Robustness.Hodge.gaugeOf l θ E' ≤ ω θ * (v.1 * v.2 * W.unit n)
  reads : Reads l V E' (2 * x * (v.1 * v.2 * W.unit n))
  same : SameRanks l V ((Transport.Frame.rowModuleFunctor _ _).obj ((Prime.Split.sq ⊤ Z).twist (F.deg S.g n + o)))

attribute [instance] Pairing.ring Pairing.algebra Pairing.big

end Strong

theorem Products.Generic.Site.Rounds.agrees {κ : Type} {S : Site W} {o : κ → _} {T x n Q} (r : S.Rounds o T x n Q) : ∃ π : W.M n ⟶ Transport.Frame.rowsOf Q, ∀ k, ∀ᶠ i in atTop, ∀ Z,
    letI V := (S.add (o k)).space (T k) n i; Agrees π (F.deg ((S.add (o k)).far i) n) Z (x * S.unit n i + (xs Z V + xs V Z)) := by
  refine r.2.imp fun π near k => ?_
  filter_upwards [(near k).1 1 one_pos 1 one_pos, (near k).2] with i a b Z
  simp only [Nat.cast_one, one_mul] at a
  generalize (S.add (o k)).space (T k) n i = V at b
  have pos (A B : Submodule (W.Y n).Cᵐᵒᵖ ((S.add (o k)).Row n i)) : 0 ≤ xs A B := ENNReal.toReal_nonneg
  refine ⟨le_add_of_le_of_nonneg a (add_nonneg (pos ..) (pos ..)), (relLength_triangle₂ _ V _).trans ?_, (relLength_triangle₂ _ V _).trans ?_⟩ <;>
    linarith only [b, pos Z V, pos V Z, pos V (π.app _).hom.ker, pos (π.app _).hom.ker V]

end

end FormsAsCovers.Summit
