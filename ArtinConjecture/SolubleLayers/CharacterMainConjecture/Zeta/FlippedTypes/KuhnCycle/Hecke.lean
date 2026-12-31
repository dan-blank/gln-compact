import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ConeIntegrals
import ForMathlib.Compatibility.Lemmas
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.HeckeSeries

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.KuhnCycle
open Cones MeasureTheory Matrix NumberField NumberField.Units Function
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (Φ : Fin (n + 1) → K →+* ℂ) (e e' : Fin (n + 1) → ℕ)

def nu (x : K) (σ : Fin (n + 1)) : ℝ := ‖Φ σ x‖ ^ 2
def em : K →+ Fin (n + 1) → ℂ := (RingHom.pi Φ).toAddMonoidHom
@[simp] theorem em_apply (x σ) : em Φ x σ = Φ σ x := rfl

def un : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
@[simp] theorem coe_integerUnit (γ : (𝓞 K)ˣ) : (un γ : K) = γ := rfl

variable {Φ} (hΦ : Bijective (Sum.elim Φ fun i => ComplexEmbedding.conjugate (Φ i)))
include hΦ

variable {η : (Fin n → ℤ) → (𝓞 K)ˣ} {u : Fin n → Fin (n + 1) → ℝ} (ind : LinearIndependent ℝ (vecCons 1 u))
  (hη : ∀ m, nu Φ (η m) = unit u m) {Cn : Set (Pl K)} {φ : K × UnitsAt Cn → ℂ}
include ind hη

end ArtinSoluble.C.Zeta.Flip.KuhnCycle
