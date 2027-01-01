import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.LevelPoints
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

theorem radius_filtration_mono {K : Type} [NormedCommRing K] (C : Ce K) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) : C.G ρ₁ ≤ C.G ρ₂ :=
  AddSubgroup.closure_mono (Set.image_mono fun _ hu => ⟨hu.1, hu.2.trans h⟩)

end PadicSections.G.LocalCurveModels
