import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Levels
import AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.CommonExtension
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)

theorem Bl_mono₃ {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
    {M : GaussModel b F} {k k' : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {a : κ} {n : Fin M.n → ℕ} {u u' : ∀ i, Fin (n i) → PtL a (M.Fb i)} {N : ℕ}
    (h : IsRationalDualBasisFamily M k τ a u u' N) (hk : k.1 ≤ k'.1) : IsRationalDualBasisFamily M k' τ a u u' N := by
  intro i
  obtain ⟨h1, h2⟩ := h i
  refine ⟨h1, fun s => ?_⟩
  obtain ⟨x, hx0, hx1, hxg, hr⟩ := h2 s
  exact ⟨x, hx0, hx1, fun σ hσ => hxg σ ⟨hσ.1, fun c hc => hσ.2 c (hk hc)⟩, hr⟩
theorem Sr_mono₂ {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
    {M : GaussModel b F} {k k' : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (h : M.ActsWithinComponentClasses k τ) (hk : k.1 ≤ k'.1) : M.ActsWithinComponentClasses k' τ :=
  fun σ hσ => h σ ⟨hσ.1, fun c hc => hσ.2 c (hk hc)⟩
end PadicSections.G.LocalCurveModels
