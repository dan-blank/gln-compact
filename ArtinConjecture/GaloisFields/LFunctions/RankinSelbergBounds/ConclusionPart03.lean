import ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.UniformLanglandsTriple
set_option autoImplicit false
open NumberField Complex Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places
def FiniteRankinSelbergComparison : Prop := ForallTwistData fun _ _ _ _ _ _ _ _ _ T gc => ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ R : ℕ, ∃ B : ℝ, ∀ Tw n, ∃ K₁ > (0:ℝ),
  ∀ π π', (base T).rank π ≤ R → (base T).rank π' ≤ R → ∃ g, IsEntireRankinSelbergExtension (W0 T Tw n gc) π π' g ∧ ∃ η E,
    ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r π.out.1 π'.out.1 η ∧ ArtinGalois.AutomorphicAnalyticInputs.IsFin η (fun s => (s - 1) ^ ArtinGalois.AutomorphicAnalyticInputs.δ π.out.1 π'.out.1) E ∧
    ∀ t : ℝ, K₁ * ((base T).cond π * (base T).cond π') ^ (-B) * ‖E (1 + t * I)‖ ≤ ‖g (t * I)‖
def BrumleyBoundOfUniformComparison : Prop := FiniteRankinSelbergComparison → BrumleyBoundOfContinuation
end ArtinGalois.PW
