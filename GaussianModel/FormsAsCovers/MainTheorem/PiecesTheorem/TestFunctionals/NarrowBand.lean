import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AwayFromInfinity
import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.SelfDuality
import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.DualPlaces
import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Algebra.FinitePlaces
import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.ModelAlgebras
import GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.BandTests

noncomputable section
namespace FormsAsCovers.Summit.Generic
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space NumberField Fibres
open Grand (HasField Fld)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph)
open FormsAsCovers.Near.Copy (whole)
variable {P : Type} [Divisors P] {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)] [NeZero N] [NeZero n] {pr : P → Pair n} {σ C : ℝ} {ψ : ℝ → ℝ}
  {W v : P → ℝ} (places : FormsAsCovers.Tests.Hecke.Places (sharp pr) (fun p => (pr p).chain) fun p => graph (pr p).det) (level : IsConvex fun p => (pr p).chain.zp N)
include places level

theorem isConcaveBand (div : W ∈ (whole P).Div) (cv : IsConvex v) (concave : ∀ p ∈ sharp pr, 0 < W p → v p = -W p) (pos : 0 < C)
    (le : ∀ p s, |s - σ| ≤ 1 / 4 → graph (pr p).det s ≠ 0 → W p ≤ C * graph (pr p).det s) : IsConcaveBandAtFinitePlaces ((W - C • fun p => (pr p).chain.zp N) ⊔ 0) N pr σ := by
  have d := sup_div (sub_mem div (Submodule.smul_mem _ C (mem_div (Y := whole P) level))) (zero_mem _)
  have nn (p) : 0 ≤ (pr p).chain.zp N := le_max_right ..
  refine ⟨d, le_sup_right, ⟨_, ⟨_, cv.add (level.const_mul pos.le), rfl⟩, fun p q => ?_⟩, C, on_div d, fun _ => le_max_right .., pos, fun i p q m l => ?_⟩
  · replace q : 0 < W p - C * (pr p).chain.zp N := (lt_max_iff.1 q).resolve_right (lt_irrefl 0)
    change -max (W p - C * (pr p).chain.zp N) 0 = v p + C * (pr p).chain.zp N
    rw [max_eq_left q.le, concave p p.2 (by nlinarith [nn p])]; ring
  have t := i.lt_graph places q
  refine le_of_le_of_eq (max_le ?_ (mul_pos pos (sub_pos.2 t)).le) (congrArg (C * ·) (i.add_main q m).symm)
  exact (sub_le_sub_right (le p _ l ((nn p).trans_lt t).ne') _).trans (mul_sub ..).ge

end FormsAsCovers.Summit.Generic
