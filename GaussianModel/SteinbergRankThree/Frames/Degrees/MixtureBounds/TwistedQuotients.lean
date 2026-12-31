import GaussianModel.SteinbergRankThree.Frames.Degrees.MixtureBounds.Submodularity

noncomputable section

namespace SteinbergRankThree.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Hodge Hodge.Variety Finset

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {W K C W' K' C' U U' N : Ω.Sub Unit} {S T : Set Site} {θ : ℝ}

variable (V) in
structure Twist (S : Set Site) (W K C : Ω.Sub Unit) : Prop where
  finite : V.Finite (sys W K)
  const : V.const C
  le : C ≤ W
  exc_complement : exc C K = rk C
  excess_eq_rank_complement : exc W K = rk C
  on_W : On S W
  on_K : On S K
  on_C : On S C

variable (V) in
structure Good (W K C U : Ω.Sub Unit) : Prop where
  le : U ≤ C
  field : V.field U
  tame : Tame V (sys W (U ⊔ K))

namespace Twist
variable (t : Twist V S W K C)
include t

theorem field_K : V.field K := (Sys.over_sys.1 t.finite.over).2.1
theorem pos : 0 < rk C := t.excess_eq_rank_complement ▸ (Sys.over_sys.1 t.finite.over).2.2

theorem sys_mul (s : Twist V T W' K' C') (d : Disjoint S T) : sys W K * sys W' K' = sys (W ⊓ W') (K ⊔ K') :=
  sys_mul_of_disjoint d t.on_W t.on_K s.on_W s.on_K

theorem rk_inf (d : Disjoint T S) (u : On T U) : rk (U ⊓ C) = rk U * rk C := (On.indep u t.on_C d).rk_inf

theorem mul (s : Twist V T W' K' C') (d : Disjoint S T) : Twist V (S ∪ T) (W ⊓ W') (K ⊔ K') (C ⊓ C') where
  finite := t.sys_mul s d ▸ t.finite.mul s.finite
  const := Class.inf _ t.const s.const
  le := inf_le_inf t.le s.le
  exc_complement := by rw [excess_inf_sup_of_on_compl₂ t.on_C t.on_K (On.compl s.on_C d) (On.compl s.on_K d), t.exc_complement, s.exc_complement, s.rk_inf d t.on_C]
  excess_eq_rank_complement := by rw [excess_inf_sup_of_on_compl₂ t.on_W t.on_K (On.compl s.on_W d) (On.compl s.on_K d), t.excess_eq_rank_complement, s.excess_eq_rank_complement, s.rk_inf d t.on_C]
  on_W := Class.inf _ (On.inl t.on_W) (On.inr s.on_W)
  on_K := Class.sup _ (On.inl t.on_K) (On.inr s.on_K)
  on_C := Class.inf _ (On.inl t.on_C) (On.inr s.on_C)

theorem sup_eq : C ⊔ W ⊓ K = W := eq_of_le_of_rk_le (sup_le t.le inf_le_left) <| by
  have : rk (C ⊔ W ⊓ K) - rk (W ⊓ K) = exc C K := excess_inf_right_of_le₂ t.le K
  linarith [t.exc_complement, t.excess_eq_rank_complement, excess_eq_rank_sub_rank_inf₂ W K]

end Twist

variable [Complete Ω] {ξ : V.Cl}

def surplus (ξ : V.Cl) (θ : ℝ) (W K U : Ω.Sub Unit) : ℝ := ξ ⬝ V.chern (sys W (U ⊔ K)) - exc W (U ⊔ K) * (ξ ⬝ V.cls (sys W K) + θ)

end SteinbergRankThree.Twisted
