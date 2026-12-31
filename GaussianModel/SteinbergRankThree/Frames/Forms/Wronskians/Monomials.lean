import GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.Defs
import GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorAlongGraph
import GaussianModel.SteinbergRankThree.PadicHalfSpace.CanonicalWeight

noncomputable section

namespace SteinbergRankThree.Lam.Wronskian
open Half Casimir Finset Submodule
open scoped NNReal Pointwise

variable [Datum] {J : Type} [Fintype J] [DecidableEq J] {𝕜 : Coef} {y : Hs} {n : ℕ}

variable (𝕜) in
def polys (n : ℕ) : Submodule 𝕜.int (Hs → Cl) := span _ (.range fun (e : TernaryMonomialExponent n) z => ∏ a, z.vec a ^ e.1 a)

instance : SetLike.GradedMonoid (polys 𝕜) where
  one_mem := subset_span ⟨⟨0, by simp⟩, by simp [Pi.one_def]⟩
  mul_mem m n f g a b := by
    refine span_mono ?_ ((span_mul_span ..).le (mul_mem_mul a b))
    rintro _ ⟨_, ⟨d, rfl⟩, _, ⟨e, rfl⟩, rfl⟩
    exact ⟨⟨d.1 + e.1, by simp [sum_add_distrib, d.2, e.2]⟩, by ext; simp [pow_add, prod_mul_distrib]⟩

end SteinbergRankThree.Lam.Wronskian
