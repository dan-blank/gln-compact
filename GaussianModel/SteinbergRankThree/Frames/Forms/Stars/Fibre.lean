import GaussianModel.SteinbergRankThree.Lamination.FrameRank.UpperBound.Spanning
import GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.Defs

noncomputable section

namespace SteinbergRankThree.Lam.Upper

open Half Function Finset Casimir
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] [DecidableEq ι] {𝕜 : Coef} {f : (ι → Hs) → Cl} {d n : ι → ℕ} {o : ι} {B : ℝ≥0} {y z : ι → Hs}

def polys (x : Hs) (n : ℕ) : Submodule Cl (Hs → Cl) := .span Cl (.range fun d : Jet Hs (n + 1) => monomialAt x d.1)

theorem monomial_mem (x : Hs) {d : Var Hs →₀ ℕ} {n} (l : d.degree ≤ n) : monomialAt x d ∈ polys x n :=
  Submodule.subset_span ⟨⟨d, Nat.lt_succ_of_le l⟩, rfl⟩

instance (x : Hs) : SetLike.GradedMonoid (polys x) where
  one_mem := by convert monomial_mem x (d := 0) (n := 0) (by simp); ext; simp [monomialAt]
  mul_mem m n f g a b := by
    refine Submodule.span_le.2 ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul a b))
    rintro _ ⟨_, ⟨⟨d, k⟩, rfl⟩, _, ⟨⟨e, l⟩, rfl⟩, rfl⟩
    refine Set.mem_of_eq_of_mem (funext fun y => ?_) (monomial_mem x (d := d + e) (by rw [map_add]; omega))
    simp only [monomialAt, Pi.mul_apply, Finsupp.add_apply, pow_add, prod_mul_distrib]

end SteinbergRankThree.Lam.Upper
