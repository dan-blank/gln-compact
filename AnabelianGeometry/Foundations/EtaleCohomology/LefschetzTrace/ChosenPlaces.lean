import Mathlib
import AnabelianGeometry.Foundations.EtaleCohomology.LefschetzTrace.ConstantSubfield

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

section PlB

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K}
  {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
  {S : Set (HPlace (kF (K := K) p) L)} {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}
  {a : ℕ} {dg : X.I → ℕ} {gF : X.I → X.G}

theorem comap_act_eq_of_mem_group (g : X.G) (w : ValuationSubring (HE.Cl K)) :
    (HE.act g.1 w).comap (algebraMap X.F (HE.Cl K)) = w.comap (algebraMap X.F (HE.Cl K)) := by
  ext y
  simp only [HE.act, ValuationSubring.mem_comap]
  change g.1.symm (y : HE.Cl K) ∈ w ↔ (y : HE.Cl K) ∈ w
  rw [show g.1.symm (y : HE.Cl K) = y from (IntermediateField.mem_fixingSubgroup_iff _ _).1 (X.G.inv_mem g.2) y y.2]

end PlB

end AffineCurveCorrespondences
end G
end PadicSections
