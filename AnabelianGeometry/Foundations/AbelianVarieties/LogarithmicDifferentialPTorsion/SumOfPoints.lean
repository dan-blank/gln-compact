import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ThetaLatticeShift
import AnabelianGeometry.Foundations.Curves.RegularDifferentials.CanonicalDimension
import AnabelianGeometry.Foundations.Curves.GeneralPoints.Avoidance
import AnabelianGeometry.Foundations.Curves.DeterminantSymmetry.FixedDivisorSupport
import AnabelianGeometry.Foundations.Curves.DeterminantSymmetry.Degrees
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.ClosedFieldOfPoints
import AnabelianGeometry.Foundations.AbelianVarieties.BaseChange.ClosedExtension

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace PointSumDivisorSplitting

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem mul_mem_riemannRochSpace_sub (C : Cv K Ω) {Z Dg : C.Dv} {g h : C.F} (hh : h ∈ B.LSp Z) (hg : B.IsDivOf Ω C.F g Dg) :
    g * h ∈ B.LSp (Z - Dg) := by
  rw [mem_riemannRochSpace_iff₄] at hh ⊢
  intro V t ht
  have hvt := B.Voc_unif_ne_zero V ht
  rw [map_mul, hg V t ht]
  have e : -((Z - Dg) V) = Dg V + -(Z V) := by simp [Finsupp.sub_apply]; ring
  rw [e, zpow_add₀ hvt]
  gcongr
  exact hh V t ht

end PointSumDivisorSplitting

end PadicSections.G.Mv
