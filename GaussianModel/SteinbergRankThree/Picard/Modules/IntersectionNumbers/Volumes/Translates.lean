import GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Translates.Classes

namespace SteinbergRankThree

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Power Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {X X' Z : Sys Ω} {a a' c t ε η : ℝ}

namespace Surface.Var

variable {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {K : Set G}

theorem shifted_shifted (x : X.Over v.const v.field) (g h : G) : v.shifted h (v.shifted g X) = v.shifted (g * h) X := by
  have ⟨n, a, _⟩ := x
  exact (Sys.map_sys _ (v.act.mem _ (v.const_le n)) (v.act.mem _ a)).trans
    congr(sys $(v.act.mul_apply g h (v.const_le n)) $(v.act.mul_apply g h a)).symm

variable [IsRich Ω] [v.Pointed] (x : v.variety.Finite X) (x' : v.variety.Finite X') (k : IsCompact K) (a0 : 0 ≤ a) (a1 : 0 ≤ a') (c0 : 0 ≤ c)
  (e : 0 < ε) (w : 0 < η) (lt : ∀ g ∈ K, letI ζ := a • v.variety.cls X + v.shiftCl g (a' • v.variety.cls X'); c - ε < ζ ⬝ ζ)
include x x' k a0 a1 c0 e w lt

end Surface.Var

end SteinbergRankThree
