import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.Reduction
import AnabelianGeometry.Foundations.Curves.PicardTorsion.AutomorphismMatrix
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

theorem galoisSubgroup_inv_mem {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {σ : Au l} (h : IsIsometryFixingField k σ) : IsIsometryFixingField k σ⁻¹ :=
  ⟨fun z => by
    have := h.1 (σ.symm z)
    rw [σ.apply_symm_apply] at this
    exact this.symm, fun c hc => by
    show σ.symm c = c
    rw [σ.symm_apply_eq]
    exact (h.2 c hc).symm⟩

end PadicSections.G.LocalCurveModels
