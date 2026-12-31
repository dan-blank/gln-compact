import Mathlib
import AnabelianGeometry.Foundations.Statements.CurveModels.Constants
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import AnabelianGeometry.Foundations.Statements.CanonicalModel.Basic
noncomputable section
open Classical IntermediateField IsLocalRing
namespace PadicSections.G.ShimuraCanonicalModel
open PadicSections.B PadicSections.V
open ArtinSchreierPicard (Val)
structure Gd (p : ℕ) (O : ValuationSubring ℂ) (F : Type) [Field F] [Algebra ℂ F] where
  Fb : Type
  fi : Field Fb
  ag : Algebra (ResidueField O) Fb
  G : GoodRed ℂ O F Fb
  rd : HPlace ℂ F → HPlace (ResidueField O) Fb
  x : F
  ok : IsPadicPlaceOfComplex p O ∧ (∀ V W, G.RedAt V W ↔ rd V = W) ∧ x ∈ G.A ∧ Transcendental (ResidueField O) (G.red x) ∧
    0 < Module.finrank ℂ⟮x⟯ F ∧ Module.finrank ℂ⟮x⟯ F = Module.finrank (ResidueField O)⟮G.red x⟯ Fb
attribute [instance] Gd.fi Gd.ag
end PadicSections.G.ShimuraCanonicalModel
