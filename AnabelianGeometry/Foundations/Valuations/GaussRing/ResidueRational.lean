import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Existence

noncomputable section

namespace PadicSections
namespace G
namespace GaussResidueInRatFunc

open GenusZeroSpecialisation HR SpecialisationDatum SpecialisationGaussData Polynomial

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem mem_w_iff (P : Pre l a u) (f : RatFunc (HE.Cl K)) :
    algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) f ∈ P.w ↔ f ∈ P.Ot := by
  rw [← P.wOver]; rfl

theorem cM_mem (P : Pre l a u) (c : u) : cM l a (c : HE.Cl K) ∈ P.w := by
  rw [cM, mem_w_iff, IsScalarTower.algebraMap_apply (HE.Cl K) (HE.Cl K)[X] (RatFunc (HE.Cl K))]
  refine (P.gauss _).2 fun m => ?_
  rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coeff_C]
  split_ifs
  · exact c.2
  · exact u.zero_mem

theorem tM_mem_valuationSubring (P : Pre l a u) : tM l a ∈ P.w := by
  rw [tM, mem_w_iff, ← RatFunc.algebraMap_X]
  refine (P.gauss _).2 fun m => ?_
  rw [coeff_X]
  split_ifs
  · exact u.one_mem
  · exact u.zero_mem

def cu (P : Pre l a u) : u →+* P.w :=
  ((algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)).comp
    ((algebraMap (HE.Cl K) (RatFunc (HE.Cl K))).comp u.subtype)).codRestrict P.w
    (fun c => cM_mem P c)

def phi (P : Pre l a u) : u[X] →+* P.w :=
  eval₂RingHom (cu P) ⟨tM l a, tM_mem_valuationSubring P⟩

theorem phi_coe (P : Pre l a u) (q : u[X]) :
    ((phi P q : P.w) : MarkedLineTower l a) = algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)
      (algebraMap (HE.Cl K)[X] (RatFunc (HE.Cl K)) (q.map u.subtype)) := by
  have h : (P.w.subtype).comp (phi P) = (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)).comp
      ((algebraMap (HE.Cl K)[X] (RatFunc (HE.Cl K))).comp (mapRingHom u.subtype)) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [phi, cu, RatFunc.algebraMap_C]
    · simp [phi, tM, RatFunc.algebraMap_X]
  exact RingHom.congr_fun h q

theorem j_phi (P : Pre l a u) (q : u[X]) :
    P.j (IsLocalRing.residue P.w (phi P q)) = algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))
      (algebraMap (ClosureResidueField u)[X] (RatFunc (ClosureResidueField u)) (q.map (IsLocalRing.residue u))) := by
  have h : (P.j.comp (IsLocalRing.residue P.w)).comp (phi P) =
      (algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))).comp
      ((algebraMap (ClosureResidueField u)[X] (RatFunc (ClosureResidueField u))).comp (mapRingHom (IsLocalRing.residue u))) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · have := P.jC (c : HE.Cl K) c.2 (cM_mem P c)
      simp only [RingHom.comp_apply, phi, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_C,
        RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
      exact this
    · have := P.jT (tM_mem_valuationSubring P)
      simp only [RingHom.comp_apply, phi, coe_eval₂RingHom, eval₂_X, coe_mapRingHom, Polynomial.map_X, RatFunc.algebraMap_X]
      exact this
  exact RingHom.congr_fun h q

end GaussResidueInRatFunc

open GenusZeroSpecialisation HR SpecialisationDatum SpecialisationGaussData Polynomial GaussResidueInRatFunc

end G
end PadicSections
