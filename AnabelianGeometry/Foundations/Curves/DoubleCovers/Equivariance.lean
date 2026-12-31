import Mathlib
import AnabelianGeometry.Foundations.Curves.DoubleCovers.DivisorPullPush

noncomputable section

namespace PadicSections
namespace G
namespace QuadraticCoverEquivariance

open PadicSections.B QuadraticCoverFibre QuadraticCoverDivisor

variable {k C Y : Type} [Field k] [Field C] [Field Y] [Algebra k C] [Algebra k Y]
  [Algebra C Y] [IsScalarTower k C Y]

theorem symm_algebraMap_comm_of_equivariant (sC : ConstantPreservingAut₃ k C) (sY : ConstantPreservingAut₃ k Y)
    (hs : ∀ c : C, sY.σ (algebraMap C Y c) = algebraMap C Y (sC.σ c)) (c : C) :
    sY.σ.symm (algebraMap C Y c) = algebraMap C Y (sC.σ.symm c) := by
  rw [RingEquiv.symm_apply_eq, hs, RingEquiv.apply_symm_apply]

def conj (sC : ConstantPreservingAut₃ k C) (sY : ConstantPreservingAut₃ k Y)
    (hs : ∀ c : C, sY.σ (algebraMap C Y c) = algebraMap C Y (sC.σ c)) (τ : Y ≃ₐ[C] Y) :
    Y ≃ₐ[C] Y :=
  AlgEquiv.ofRingEquiv (f := sY.σ.symm.trans (τ.toRingEquiv.trans sY.σ)) (fun c => by
    change sY.σ (τ (sY.σ.symm (algebraMap C Y c))) = algebraMap C Y c
    rw [symm_algebraMap_comm_of_equivariant sC sY hs, AlgEquiv.commutes, hs, RingEquiv.apply_symm_apply])

variable [IsAlgClosed k] (hC : IsFunField k C) (hY : IsFunField k Y)

end QuadraticCoverEquivariance
end G
end PadicSections
