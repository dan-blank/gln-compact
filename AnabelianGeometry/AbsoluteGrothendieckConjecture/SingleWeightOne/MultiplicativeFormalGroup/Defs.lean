import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.LeafBundle
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Evaluation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.MultiplicativeFormalGroup.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionIdentities.Derivation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.LogTermNorms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormalFormUniqueness

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

def groupAlgebraExpMap : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →ₐ[S.PS] S.PS :=
  AddMonoidAlgebra.lift S.PS S.PS (padicRationalSpace p S.h)
    { toFun := fun a => S.expLin (S.lin (Multiplicative.toAdd a))
      map_one' := by
        show S.expLin (S.lin 0) = 1
        rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_zero, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_zero]
      map_mul' := fun a b => by
        show S.expLin (S.lin (Multiplicative.toAdd a + Multiplicative.toAdd b)) = _
        rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_add, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_add] }

theorem groupAlgebraExpMap_single (a : padicRationalSpace p S.h) (f : S.PS) :
    groupAlgebraExpMap S (AddMonoidAlgebra.single a f) = f * S.expLin (S.lin a) := by
  rw [groupAlgebraExpMap, AddMonoidAlgebra.lift_single, smul_eq_mul]
  rfl

theorem span_rel_le_ker_groupAlgebraExpMap : Ideal.span S.rel ≤ RingHom.ker (groupAlgebraExpMap S).toRingHom := by
  rw [Ideal.span_le]
  rintro x ⟨t, -, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
    groupAlgebraExpMap_single, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_zero, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_zero,
    one_mul, mul_one, sub_self]

def ainfExpMap : S.Ainf →+* S.PS :=
  Ideal.Quotient.lift (Ideal.span S.rel) (groupAlgebraExpMap S).toRingHom fun _ hx => span_rel_le_ker_groupAlgebraExpMap S hx

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
