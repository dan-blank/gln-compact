import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.LinearDisjointness
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionTraces
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.LinearDisjointness

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.GA (eq_zero_of_sum_const_mul_eq_zero_of_linearIndependent)
variable {k k' F Ω : Type} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k'] [IsAlgClosed k]
  [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Field Ω]

variable [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem constants_eq_zero_of_linearIndependent (i : F →+* Ω) (j : RatFunc k' →+* Ω)
    (hcomp : j.comp (constExt k k') = i.comp (algebraMap (RatFunc k) F)) {m : ℕ} (a : Fin m → k') (g : Fin m → F)
    (hg : LinearIndependent k g) (h : ∑ l, j (algebraMap k' (RatFunc k') (a l)) * i (g l) = 0) : a = 0 := by
  let W : Submodule k k' := Submodule.span k (Set.range a)
  have : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range a)
  let b := Module.finBasis k W
  have hW : ∀ l, a l ∈ W := fun l => Submodule.subset_span ⟨l, rfl⟩
  have ha : ∀ l, a l = ∑ s, algebraMap k k' (b.repr ⟨a l, hW l⟩ s) * (b s : k') := fun l => by
    have := congrArg Subtype.val (b.sum_repr ⟨a l, hW l⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] at this
    exact this.symm
  have e : ∀ c : k, j (algebraMap k' (RatFunc k') (algebraMap k k' c)) = i (algebraMap k F c) := fun c => by
    rw [← ext_constExt_C, IsScalarTower.algebraMap_apply k (RatFunc k) F]
    exact RingHom.congr_fun hcomp _
  have h1 := eq_zero_of_sum_const_mul_eq_zero_of_linearIndependent i j hcomp (fun s => (b s : k')) (b.linearIndependent.map' W.subtype (Submodule.ker_subtype W))
    (fun s => ∑ l, b.repr ⟨a l, hW l⟩ s • g l) (by
      rw [← h]
      simp only [map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      conv_rhs => rw [ha l]
      rw [map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, map_mul, e, Algebra.smul_def, map_mul]
      ring)
  funext l
  rw [ha l]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Fintype.linearIndependent_iff.mp hg _ (h1 s) l, map_zero, zero_mul]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
