import ArtinConjecture.GaloisFields.Statements.ThetaSystems.LevelAndConductorCount
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l4n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L4
variable {k : Fld} [NumberField k] [IsCMField k]
def SpectralDataWeight {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
    (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) (s : ℝ) (x : ArtinGalois.Pair.Dat k) : ENNReal :=
  ∑' c : Cf (base T) r, ∑' t : LiftSummationSet Sg c.2.1 x,
    (Nat.card {e : Equiv.Perm (Fin c.1) // c.2.1 ∘ e = c.2.1 ∧ t.1 ∘ e = t.1} : ENNReal) * ENNReal.ofReal (Cc c.2.1 t.1 ^ s)
def Trans : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (r : ℕ) (s : ℝ) (Λ : ConfigurationMeasure k)
  (Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ),
  (∀ (m : ℕ) (π : Fin m → Form k), ∑ a, (π a).out.1.n = r → ∀ F : (Fin m → ℝ) → ℂ, Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) →
    HasSum (fun t => ∫ x, lift (Sg t) π F x * d t x ∂ν t) (∫ t, F t * Λ.d π t ∂Λ.ν π)) →
  ∑' c : Cf (base T) r, ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ s * ‖Λ.d c.2.1 t‖) ∂Λ.ν c.2.1 ≤
    ∑' t, ∫⁻ x, SpectralDataWeight T (Sg t) r s x * ‖d t x‖₊ ∂ν t
end ArtinGaloisProofs.a12_l4n
