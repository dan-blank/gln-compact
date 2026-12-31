import ZilberPink.Siegel.GaloisAction.MarkingsIsogenyKey
import ZilberPink.Siegel.GaloisAction.ThetaSeries
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaGaloisAction
open Matrix Complex MvPolynomial
variable {g : ℕ} {N : ℕ} {σ : ℂ ≃+* ℂ}

def TraceExponential (N : ℕ) (τ : Pt g) (G : Matrix (Fin g) (Fin g) ℤ) : ℂ := ex ((mc G * τ).trace / (2 * N ^ 2))
theorem traceExponential_add (τ : Pt g) (G G' : Matrix (Fin g) (Fin g) ℤ) : TraceExponential N τ (G + G') = TraceExponential N τ G * TraceExponential N τ G' := by
  simp [TraceExponential, add_mul, add_div, ex_add]
def ConjugateExpansions (N : ℕ) (σ : ℂ ≃+* ℂ) (F F' : Pt g → ℂ) : Prop :=
  ∃ (Ξ : Type) (G : Ξ → Matrix (Fin g) (Fin g) ℤ) (b : Ξ → ℂ), (∀ ξ, 0 ≤ (G ξ).trace ∧ (G ξ).IsSymm) ∧
    (∀ C : ℤ, {ξ | (G ξ).trace ≤ C}.Finite) ∧ ∀ τ ∈ siegel g,
      HasSum (fun ξ => b ξ * TraceExponential N τ (G ξ)) (F τ) ∧ HasSum (fun ξ => σ (b ξ) * TraceExponential N τ (G ξ)) (F' τ)
theorem hs_mul {Ξ Ξ' : Type} {f : Ξ → ℂ} {f' : Ξ' → ℂ} {a a' : ℂ} (h : HasSum f a) (h' : HasSum f' a') :
    HasSum (fun p : Ξ × Ξ' => f p.1 * f' p.2) (a * a') :=
  h.mul h' (summable_mul_of_summable_norm h.summable.norm h'.summable.norm)
theorem ConjugateExpansions.mul {F F' H H' : Pt g → ℂ} (h : ConjugateExpansions N σ F F') (h' : ConjugateExpansions N σ H H') :
    ConjugateExpansions N σ (fun τ => F τ * H τ) (fun τ => F' τ * H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨Ξ', G', b', b1, b2, b3⟩ := h'
  refine ⟨Ξ × Ξ', fun p => G p.1 + G' p.2, fun p => b p.1 * b' p.2, fun p => ⟨?_, (a1 _).2.add (b1 _).2⟩,
    fun C => ((a2 C).prod (b2 C)).subset fun p hp => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · rw [trace_add]; exact add_nonneg (a1 _).1 (b1 _).1
  · have h1 : (G p.1).trace + (G' p.2).trace ≤ C := by simpa using hp
    have h2 := (a1 p.1).1
    have h3 := (b1 p.2).1
    exact ⟨show (G p.1).trace ≤ C by linarith, show (G' p.2).trace ≤ C by linarith⟩
  · simpa only [traceExponential_add, mul_mul_mul_comm (b _)] using hs_mul (a3 τ hτ).1 (b3 τ hτ).1
  · simpa only [traceExponential_add, map_mul, mul_mul_mul_comm (σ (b _))] using hs_mul (a3 τ hτ).2 (b3 τ hτ).2
def dg (g : ℕ) (k : ℤ) : Mat g ℤ := fromBlocks (k • 1) 0 0 1
theorem diagonalTwist_one : dg g 1 = 1 := by simp [dg]
end SiegelZilberPink.ThetaGaloisAction
