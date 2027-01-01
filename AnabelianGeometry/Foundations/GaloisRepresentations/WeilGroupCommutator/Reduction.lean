import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.ActionOnCover
import AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.Intertwiners
import AnabelianGeometry.Foundations.Curves.PicardTorsion.AutomorphismMatrix
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

theorem Gk_mul₂ {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {σ σ' : Au l} (h : IsIsometryFixingField k σ) (h' : IsIsometryFixingField k σ') : IsIsometryFixingField k (σ * σ') :=
  ⟨fun z => by show ‖σ (σ' z)‖ = ‖z‖; rw [h.1, h'.1], fun c hc => by show σ (σ' c) = c; rw [h'.2 c hc, h.2 c hc]⟩

end PadicSections.G.LocalCurveModels
