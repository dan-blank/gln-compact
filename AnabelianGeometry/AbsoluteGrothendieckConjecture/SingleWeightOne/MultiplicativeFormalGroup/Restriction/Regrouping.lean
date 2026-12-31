import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Radii
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.CoefficientDensity
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscExponential

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
  AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA MvPowerSeries Finsupp Filter Topology

noncomputable section

variable {p : ℕ} [hpF : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

def componentOfRepresentative (b : padicRationalSpace p S.h) (x : S.Ainf) : S.PS :=
  aedeca_psi S b (Ideal.Quotient.mk_surjective x).choose

theorem componentOfRepresentative_mk (b : padicRationalSpace p S.h) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    componentOfRepresentative S b (Ideal.Quotient.mk _ y) = aedeca_psi S b y := by
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (Ideal.span S.rel) y)).choose_spec
  rw [Ideal.Quotient.eq] at h
  have := aedeca_psi_ideal S b h
  rw [map_sub, sub_eq_zero] at this
  exact this

theorem componentOfRepresentative_le (b : padicRationalSpace p S.h) {x : S.Ainf} (hx : (tateRepresentatives S x).Nonempty) :
    S.gauss (componentOfRepresentative S b x) ≤ S.qnorm x := by
  obtain ⟨y0, hy0⟩ := hx
  have : Nonempty {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) //
      (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk _ y = x} := ⟨⟨y0, hy0⟩⟩
  refine le_ciInf fun y => ?_
  obtain ⟨y1, hy1, hyx⟩ := y
  have h1 : componentOfRepresentative S b x = aedeca_psi S b y1 := by rw [← hyx, componentOfRepresentative_mk]
  rw [h1]
  exact aedeca_psi_gauss_le S b hy1

theorem exp_OP {t : padicRationalSpace p S.h} (ht : t ∈ S.T) : S.expLin (S.lin t) ∈ S.PolydiscTateAlgebra ⊤ :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_exp_mem (S.lin t) (fun _ => Subfield.mem_top _)
    (fun j => lt_of_le_of_lt (gnorm_term_le S t j) ht)

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
