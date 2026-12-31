import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.TubeBounds
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Walls.FlatBound

namespace FormsAsCovers.Infinity.True.Wall

open Tests Space Sheaves Filter Topology Near.Arch Near.Copy
open Grand.Limit (Divisors IsConvex DominatedSizeLE)
open FormsAsCovers.Graph (IsDivisor Pair)
open FormsAsCovers.Infinity.Norm (Setup)
open Near (KilledByDominatedDivisor NormOn DeepNorm NearConvex)
open Polar (large)
open MvPolynomial (X rename)

variable {P Q : Type} {Y : Space P} {Z : Space Q}

theorem near_copy {φ : P ↪ Q} (copy : IsCopy Y Z φ) {z : P → ℝ} {z' W u A} {t : ℝ} (pt : 0 < t) (pz : 0 ≤ z) (e : z' ∘ φ = t • z) (h : NearConvex Z z' W A u) :
    NearConvex Y z (W ∘ φ) (φ ⁻¹' A) (u ∘ φ) := by
  obtain ⟨v, c, h⟩ := h
  refine ⟨_, copy v c, fun ε p => ?_⟩
  obtain ⟨l, h⟩ := Eventually.exists (h (ε / t) (by positivity))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (l * t)] with k le p i deep
  replace e : z' (φ p) = t * z p := congrFun e p
  exact (h _ i (deep.trans_le' (by rw [e, ← mul_assoc]; exact mul_le_mul_of_nonneg_right le (pz p)))).trans_eq (by rw [e]; field_simp)

theorem exists_edge {k} {z W G ξ η : Q → ℝ} {a b : Fin k → _} {Θ} (edge : Near.IsEdge Z z W G ξ η a b) (thom : Near.IsThom Z k z ξ η Θ) (band : Near.IsBand Z z W) (C K) :
    ∃ H ∈ Z.Convex, ∀ (S : Data Y) {φ : P ↪ Q} {t : ℝ}, IsCopy Y Z φ → 0 < t → z ∘ φ = t • S.F.z → W ∘ φ = S.W → S.F.C = C → S.K = K → H ∘ φ ∈ S.F.Tame →
      S.Tiny (KilledByDominatedDivisor · 1 (G ∘ φ)) (rename (· ∘ φ) Θ) → ∃ b > 0, ∃ c > 0, c ≤ 1 ∧
        ∀ᶠ x in S.late, NormOn x.T (fun M => x.T.Kills (c • G ∘ φ) M ∧ KilledByDominatedDivisor x.T c (S.deep x.l) M) (rename (· ∘ φ) Θ) (b * x.s) := by
  obtain ⟨B, pB, H, cH, main⟩ := edge.small thom band C K one_pos
  refine ⟨H, cH, ?_⟩
  rintro S φ t copy pt ez eW rfl rfl ⟨R, pR, dom⟩ tiny
  obtain ⟨c, ⟨pos, one⟩, ⟨-, c₁⟩, -, c₂⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) ((eventually_mul t one_pos).and (eventually_mul (R * S.F.R) one_pos))).exists
  have lim : Tendsto (Near.Copy.moved · φ pos) Y.rich Z.rich := le_countableGenerate_iff_of_countableInterFilter.2 <| Set.forall_mem_image.2 fun u c =>
    (eventually_nef (copy u c)).mono fun T => T.Nef.smul_mem pos.le
  refine ⟨B / c ^ (k - 1), by positivity, c, pos, one, ?_⟩
  refine ((S.F.rich ((lim.eventually main).and (hasDegree_thom (pos := pos) thom copy edge.left.div edge.right.div))).and
    ((Near.Arch.eventually_dom dom pR).and (tiny.deep one_pos))).mono ?_
  rintro T ⟨⟨main, degree⟩, dom, top⟩ s long layers
  replace top : DeepNorm T (z ∘ φ) (W ∘ φ) (fun M => (Near.Copy.moved T φ pos).LiesOn z M ∧ KilledByDominatedDivisor (Near.Copy.moved T φ pos) 1 G M) (rename (· ∘ φ) Θ) (1 * s) := by
    simp only [Near.Copy.moved_liesOn, Near.Copy.liesOn_move, ez, eW, deepNorm_smul S.F.nonneg pt, liesOn_smul pt]
    exact Eventually.mono (top s long layers) fun _ x _ _ t M ⟨⟨on, G, p, d, k, l⟩, deep⟩ => x t ⟨⟨on, _, Near.Copy.move_nonneg φ pos p, Near.Copy.moved_dom.1 d, k, by
      simpa only [Near.Copy.moved_liesOn, Near.Copy.liesOn_move] using l⟩, deep⟩
  obtain ⟨l, main⟩ := (main (rules_moved long.rules) (by
      rw [PointedCone.mem_comap, map_sub, move_lift, Near.Copy.move_eq]
      simpa using ((dom.smul (abs_of_pos pos).le).mono ((mul_comm ..).trans_le c₂)).2) s long.pos
    (Near.Copy.moved_dom.2 (by rw [Near.Copy.move_eq, ez, smul_smul, mul_comm]; simpa using long.fibre.smul ((abs_of_pos (mul_pos pt pos)).trans_le c₁)))
    ((degree.deepNorm.2 top).mono (by rw [one_mul]; exact mul_le_of_le_one_left long.pos.le (pow_le_one₀ pos.le one)))).exists
  replace main := (degree.deepNorm (z := z) (W := W) (a := B / c ^ (k - 1) * s)).1 (.of_forall fun _ _ _ t _ on => main.mono (le_of_eq (by field_simp)) t on.1)
  rw [ez, eW, deepNorm_smul S.F.nonneg pt] at main
  filter_upwards [main, tendsto_natCast_atTop_atTop.eventually_ge_atTop (l * t)] with j main le a χ test M ⟨kills, firm⟩
  have ⟨A, pA, dom, k, lies⟩ := firm
  refine main test ⟨⟨by simpa using! kills, Near.Copy.lift φ c A, Function.extend_nonneg (smul_nonneg (inv_pos.2 pos).le pA) le_rfl,
    Near.Copy.moved_dom.2 (by simpa using dom.mono one), by simpa using k, fun N on => ?_⟩, firm.liesOn⟩
  simp only [Near.Copy.moved_liesOn, move_lift] at on
  simp only [Near.Copy.moved_liesOn, Near.Copy.liesOn_move]
  refine (lies N on).mono fun p _ => sub_le_sub (congrFun eW p).ge ?_
  have : l * z (φ p) ≤ j * S.F.z p := by rw [show z (φ p) = t * S.F.z p from congrFun ez p, ← mul_assoc]; exact mul_le_mul_of_nonneg_right le (S.F.nonneg p)
  exact this

variable [Divisors P] {z W E : P → ℝ}

theorem eventually_tame (hY : IsWhole Y) {s : Set (P → ℝ)} (sub : s ⊆ Y.Div) (c : s.Countable) : ∀ᶠ H in large P, ∀ F : Setup Y, F.H = H → s ⊆ F.Tame := by
  have := c.to_subtype
  obtain ⟨w, pos, _, sum, -⟩ := @posSumOfEncodable 1 one_pos s (.ofCountable _)
  choose M pM dom using fun u : s => ((eventually_gt_atTop 0).and (eventually_domLE (hY.div.1 (sub u.2)))).exists
  have size (u : s) : DominatedSizeLE u.1 (M u / w u * w u) := (dom u).mono (div_mul_cancel₀ _ (pos u).ne').ge
  exact (eventually_dominates (fun u => div_pos (pM u) (pos u)) sum.summable size).mono fun _ h F e u i => ⟨_, (div_pos (pM _) (pos _)).le, h F hY e ⟨u, i⟩⟩

theorem eventually_dominatesDeepParts (hY : IsWhole Y) (dz : IsDivisor z) (concavity : IsConvex (-E)) (le : E ≤ W) : ∀ᶠ H in large P, ∀ F : Setup Y, F.z = z → F.H = H → DominatesDeepParts F W E := by
  obtain ⟨M, dz, dE⟩ := ((eventually_domLE dz).and (eventually_domLE (u := E) (by simpa using concavity.isDivisor.neg))).exists
  have := dz.1.nonneg
  have two (l : ℕ) : (2 : ℝ) ≤ l + 2 := by simp
  filter_upwards [(grows_of two (Polar.convex_divisor_aux_of_bounded fun R => 5 * (R * M)) fun l => Polar.domLE_max ((dE.sub (dz.const_mul l)).mono (by rw [l.abs_cast]; linarith))
    (((dz.const_mul 0).congr (v := 0) (by simp)).mono (by simp; positivity))).eventually two Polar.summable_squares] with H h
  rintro F rfl rfl
  exact ⟨(hY _).2 concavity, le, h.exists.imp fun _ h l => ⟨(hY _).2 (h l).1, (hY _).2 (h l).2⟩⟩

structure IsHalf (W D E : P → ℝ) : Prop where
  eq : D = E ⊔ 0
  concave : IsConvex (-E)
  le : E ≤ W
  half (p : P) : 2 * E p ≤ max (W p) 0

open NumberField
open Grand (HasField Fld frank)

variable {n j N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] {pr : P → Pair n} {ε δ : ℝ} {t l : Fin (frank n) → Fin n → ℤ} {D : P → ℝ}

end FormsAsCovers.Infinity.True.Wall
