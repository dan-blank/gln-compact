import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointStatement

namespace AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Topology
noncomputable section
open AbsoluteGrothendieck.L0 (Ctx)
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem continuous_of_left_right {Y : Type} [TopologicalSpace Y] {f : Y → CrossedProductGroup A} (h1 : Continuous fun y => (f y).left)
    (h2 : Continuous fun y => (f y).right) : Continuous f :=
  continuous_induced_rng.2 (h1.prodMk h2)

instance crossedProduct_isTopologicalGroup : IsTopologicalGroup (CrossedProductGroup A) where
  continuous_mul := by
    refine continuous_of_left_right ?_ ?_
    · simp only [CrossedProductGroup.mul_left]
      have c1 : Continuous fun q : CrossedProductGroup A × CrossedProductGroup A => A.ρ1 q.1.right q.2.left :=
        A.cont.comp ((CrossedProductGroup.continuous_right.comp continuous_fst).prodMk (CrossedProductGroup.continuous_left.comp continuous_snd))
      have c2 : Continuous fun q : CrossedProductGroup A × CrossedProductGroup A => A.co q.1.right q.2.right :=
        A.co_cont.comp ((CrossedProductGroup.continuous_right.comp continuous_fst).prodMk (CrossedProductGroup.continuous_right.comp continuous_snd))
      exact ((CrossedProductGroup.continuous_left.comp continuous_fst).mul c1).mul c2
    · simp only [CrossedProductGroup.mul_right]
      exact (CrossedProductGroup.continuous_right.comp continuous_fst).mul (CrossedProductGroup.continuous_right.comp continuous_snd)
  continuous_inv := by
    refine continuous_of_left_right ?_ ?_
    · simp only [CrossedProductGroup.inv_left]
      have c0 : Continuous fun a : CrossedProductGroup A => a.right⁻¹ := CrossedProductGroup.continuous_right.inv
      exact (A.co_cont.comp (c0.prodMk CrossedProductGroup.continuous_right)).inv.mul
        (A.cont.comp (c0.prodMk CrossedProductGroup.continuous_left.inv))
    · simp only [CrossedProductGroup.inv_right]
      exact CrossedProductGroup.continuous_right.inv

def crossedProductHomeomorphProd : CrossedProductGroup A ≃ₜ X.F × A.G1 where
  toFun a := (a.left, a.right)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := CrossedProductGroup.continuous_pair
  continuous_invFun := continuous_of_left_right continuous_fst continuous_snd

instance crossedProduct_compactSpace : CompactSpace (CrossedProductGroup A) := by
  haveI : CompactSpace A.G1 := isCompact_iff_compactSpace.1 (A.G1.isClosed_of_isOpen A.G1_open).isCompact
  exact crossedProductHomeomorphProd.symm.compactSpace

instance crossedProduct_t2Space : T2Space (CrossedProductGroup A) := crossedProductHomeomorphProd.isEmbedding.t2Space

variable (T : Pre0 A)

end
end AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
