import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
open Module PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (PicardTorsionBasis IsPrincipalDivisorOf OnK Cor)
open scoped Classical
section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {l : ℕ} [Fact l.Prime] (ζ : ℕ → k) (T : PicardTorsionBasis l k F)
variable (l) in
def RootsOfUnityCondition : Prop := ∀ m, IsPrimitiveRoot (ζ m) (l ^ m) ∧ ζ (m + 1) ^ l = ζ m
end
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
