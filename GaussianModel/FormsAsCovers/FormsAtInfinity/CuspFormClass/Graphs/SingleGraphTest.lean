import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.PointClasses
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.FiniteDepthBounds
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.Statement

namespace FormsAsCovers.Infinity.True.Single

open Tests Space Sheaves Filter Topology FormsAsCovers.Infinity.Norm Setup Near.Arch
open Near (Shallow Inherits)
open MvPolynomial (X)

variable {P ι : Type} {Y : Space P} {m n q : ℕ} {F : Setup Y} {Z : Y.Convex} {τ V V' W D C G S υ : P → ℝ} {a b c K : ℝ} {ζ ξ : ℕ → Tests.Poly P} {T : Sheaves P}

def Along (A : ι → Norm.Atlas n F.toFibre) (b : Finset ℂ) (δ : ℝ) (G : P → ℝ) : Prop :=
  ∀ p, 0 < G p → ∀ k, ∀ x ∈ (A k).Ω, (A k).At p x → ∃ c ∈ b, ‖detAt x - c‖ ≤ δ

def IsDeep (z υ V W S : P → ℝ) (l : ℕ) (G : P → ℝ) : Prop := ∀ p, 0 < G p → G p ≤ S p ∧ υ p < V p - z p ∧ l * z p < W p

theorem ultra {x : ℕ → ℝ} (h : ∀ i : ℕ, |x i| ≤ a * (b + 1 / (i + 1)) * c) :
    Tendsto x (hyperfilter ℕ) (𝓝 (limUnder (hyperfilter ℕ) x)) ∧ |limUnder (hyperfilter ℕ) x| ≤ a * b * c := by
  have top := (((tendsto_one_div_add_atTop_nhds_zero_nat.const_add b).const_mul a).mul_const c).mono_left Nat.hyperfilter_le_atTop
  rw [add_zero] at top
  have lim := tendsto_nhds_limUnder ((isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map x)
    ((top.eventually_le_const (lt_add_one _)).mono fun i l => abs_le.1 ((h i).trans l))).imp fun _ => And.right)
  exact ⟨lim, le_of_tendsto_of_tendsto' lim.abs top h⟩

theorem le_of_errors {x : ℝ} (h : ∀ i : ℕ, |x| ≤ a * (b + 1 / (i + 1)) * c) : |x| ≤ a * b * c := by simpa only [tendsto_const_nhds.limUnder_eq] using (ultra h).2

theorem IsConcaveAtInfinity.abs_le_mul_mass_of_liesOn (h : IsConcaveAtInfinity F.toFibre C) (cτ : τ ∈ Y.Convex) (le : W ≤ τ) (pK : 0 ≤ K) (one : 1 ≤ c) (dG : G ∈ Y.Div) (mem : ∀ j, ζ j ∈ F.polys) (pa : 0 ≤ a) (i l₀ : ℕ)
    (deep : ∀ p, 0 < F.z p → 0 < G p → l₀ * F.z p < W p)
    (k : ∀ L : ℕ, ∀ᶠ j in atTop, ∀ l ≥ l₀, l < L → ∀ U, IsFinite F τ U → Level F W l U → (∀ᶠ p in U, 0 < F.z p ∧ 0 < G p) → HasScaleNormBound (wider F) Z U (ζ j) a (1 / (i + 1))) :
    ∀ᶠ T in F.theories, ∀ {s}, IsLong F τ W D (fun _ : _root_.Unit => c • Z.1) K T s → ∀ {χ t}, T.IsTest (fun _ => True) 1 χ → (∃ c, T.IsTest (fun _ => True) c t) →
      (∀ M, Tendsto (fun j => T.op (ζ j) χ M) (hyperfilter ℕ) (𝓝 (t M))) → ∀ {M}, T.LiesOn (F.z ⊓ C) M →
      (∀ N, Inherits T M N → T.LiesOn (F.z ⊓ C) N → T.LiesOn (F.z ⊓ G) N) → |t M| ≤ 2 * K ^ 2 * (a * (2 * s) + 1 / (i + 1)) * T.mass M := by
  filter_upwards [of_long fun N => IsConcaveAtInfinity.abs_le (F := long N (wider F) Z) (a := a / (N + 1) + 1 / (i + 1)) ⟨h.1, h.2⟩ cτ dG (fun j => polys_long (F := wider F) (mem j))
    (by positivity) pK fun L => (k L).mono fun j k U fin on =>
      let ⟨l, a, b, level⟩ := exists_level (F := F) ((fin.1.and on).mono fun p h => ⟨deep p h.1 h.2.1, (le p).trans h.2.2⟩)
      k l a b U fin level (fin.1.and (on.mono fun _ => And.left)) N] with T h s long χ t test ⟨_, bound⟩ lim M on cuts
  have pc := one_pos.trans_le one; have := T.mass_nonneg M
  obtain ⟨N, le, h⟩ := h s long.pos long.le_one (by simpa [pc.ne'] using (long.base ()).smul (c := c⁻¹) (a := 1) (by simpa [abs_of_pos pc] using inv_le_one_of_one_le₀ one))
  grw [h long.shallow test bound lim M on fun N i on => (cuts N i on).mono fun _ _ => min_le_right .., div_eq_mul_one_div a, le]

end FormsAsCovers.Infinity.True.Single
