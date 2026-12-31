import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Matrix
def restrictNonzeroRows {C : Type} [Field C] {r : ℕ} (K : DichotomyData C r) : DichotomyData C r :=
  { Λ := K.Λ, F := K.F, T := {ζ : K.T // K.y ζ ≠ 0}, Z := K.Z, E := K.E, ev := fun ζ => K.ev ζ.1, y := fun ζ => K.y ζ.1, 𝓩 := K.𝓩, 𝓔 := K.𝓔, σ := K.σ, m := K.m }
theorem restrictNonzeroRows_valid {C : Type} [Field C] {r : ℕ} (K : DichotomyData C r) (r1 : 1 ≤ r)
    (zz : ∀ ζ (q : MvPolynomial (Fin r) C), (∃ᶠ z in K.𝓩, MvPolynomial.eval (K.y ζ z) q = 0) → ∀ z, MvPolynomial.eval (K.y ζ z) q = 0)
    (van : ∀ v : Fin r → K.Λ, (∀ ζ z, K.y ζ z ⬝ᵥ (K.ev ζ ∘ v) = 0) → v = 0)
    (le : ∃ δ ≠ 0, ∀ ζ, K.ev ζ δ ≠ 0 → ∀ S ∈ K.𝓩, ∃ γ P z, K.IsLineWithRows ζ γ P z ∧ ∀ i, z i ∈ S) : (restrictNonzeroRows K).Ok := by
  have van' : ∀ v : Fin r → K.Λ, (∀ ζ, K.y ζ ≠ 0 → ∀ z, K.y ζ z ⬝ᵥ (K.ev ζ ∘ v) = 0) → v = 0 := fun v h => van v fun ζ z => by
    by_cases o : K.y ζ = 0
    · rw [o, Pi.zero_apply, zero_dotProduct]
    · exact h ζ o z
  obtain ⟨δ, δ0, le⟩ := le
  refine ⟨fun f h => congrFun (van' (fun _ => f) fun ζ o z => ?_) ⟨0, r1⟩, fun ζ => zz ζ.1, fun v h => van' v fun ζ o => h ⟨ζ, o⟩, δ, δ0, fun ζ o => ⟨ζ.2, fun S hS => ?_⟩⟩
  · have : K.ev ζ ∘ (fun _ : Fin r => (f : K.Λ)) = 0 := funext fun _ => h ⟨ζ, o⟩
    exact (congrArg _ this).trans (dotProduct_zero _)
  · obtain ⟨γ, P, z, L, e⟩ := le ζ.1 o S hS
    exact ⟨γ, P, z, ⟨L.at0, L.det, L.sv, L.sa⟩, e⟩
end ProPGrothendieck.HyperbolicCurves
