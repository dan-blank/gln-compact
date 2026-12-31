import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.PointwiseSum
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.CutsAlongGraphs
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.FinitePlaces

namespace FormsAsCovers.Infinity.True.Single

open Tests Space Sheaves Filter Topology FormsAsCovers.Infinity.Norm Setup Near.Arch
open MvPolynomial (X)

variable {P ι : Type} {Y : Space P} {m q L : ℕ} {F : Setup Y} {Z : Y.Convex} {τ V W D C E υ : P → ℝ} {a c K y₀ η R : ℝ} {ζ ξ : ℕ → Tests.Poly P}

theorem Tends.limit (h : Tends (wider F) Z τ W C L ξ a) (pa : 0 ≤ a) (concavity : IsConcaveAtInfinity F.toFibre C) (low : C ≤ W) (cτ : τ ∈ Y.Convex) (le : W ≤ τ) (pK : 0 ≤ K) (one : 1 ≤ c) :
    ∀ᶠ T in F.theories, ∀ {s χ}, IsLong F τ W D (fun _ : _root_.Unit => c • Z.1) K T s → T.IsTest (fun _ => True) 1 χ → ∀ M, T.LiesOn (F.z ⊓ (C ⊓ ((L : ℝ) • F.z - τ))) M →
      Tendsto (fun i => T.op (ξ i) χ M) (hyperfilter ℕ) (𝓝 (nearTest T ξ χ M)) ∧ |nearTest T ξ χ M| ≤ 4 * K ^ 2 * a * s * T.mass M := by
  have top : IsConcaveAtInfinity F.toFibre ((L : ℝ) • F.z - τ) := by convert isConcaveAtInfinity_sub_smul (F := F) (C := -τ) (by simpa) (-L) using 1; module
  filter_upwards [eventually_countable_forall.2 fun k : ℕ => eventually_countable_forall.2 fun i => eventually_imp_distrib_left.2
    fun slim : ∀ U, Spot (wider F) τ W C L U → HasScaleNormBound (wider F) Z U (ξ i) a (1 / (k + 1)) =>
      (concavity.inf top).abs_le_mul_mass_of_liesOn (Z := Z) (D := D) cτ le pK one (concavity.inf top).div (fun _ => h.mem i) pa k 0 (fun p _ on => by simpa using (lt_min_iff.1 on).1.trans_le (low p))
        fun _ => .of_forall fun _ l _ _ U fin level on => slim U ⟨fin, ⟨l, by
          obtain ⟨p, ⟨z, on⟩, deep, -⟩ := (on.and level).exists
          exact_mod_cast lt_of_mul_lt_mul_right (deep.trans ((le p).trans_lt (sub_pos.1 (lt_min_iff.1 on).2))) z.le, level⟩, on.mono fun _ h => (lt_min_iff.1 h.2).1⟩]
    with T bound s χ long test M on
  have late (k : ℕ) := ((h.slim _ (show (0 : ℝ) < 1 / (k + 1) by positivity)).filter_mono Nat.hyperfilter_le_atTop).mono fun i slim =>
    bound k i slim long test (thick_top.exists_op test _) (fun _ => tendsto_const_nhds) on fun _ _ => id
  have lim := tendsto_nhds_limUnder ((isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map fun i => T.op (ξ i) χ M) ((late 0).mono fun _ => abs_le.1)).imp fun _ => And.right)
  exact ⟨lim, (le_of_errors fun k => le_of_tendsto lim.abs (late k)).trans_eq (by ring)⟩

def scaled (F : Setup Y) (Long : Sheaves P → ℝ → Prop) : Filter (Sheaves P × ℝ) := comap Prod.fst F.theories ⊓ 𝓟 {x | Long x.1 x.2}

end FormsAsCovers.Infinity.True.Single
