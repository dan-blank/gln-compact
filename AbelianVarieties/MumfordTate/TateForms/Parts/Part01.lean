import AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.Defs

open Matrix Polynomial Filter Topology

noncomputable section
namespace MumfordTateTateForms.A
open MumfordTateTateForms.Q MumfordTateTateForms.T MumfordTateTateForms.N
open MumfordTateTateForms.V (UniversalCover₂)

def Der {S : Finset ℂ} {x : Pl S} (F F' : UniversalCover₂ x → ℂ) : Prop :=
  ∀ y : UniversalCover₂ x, ∃ g : ℂ → ℂ, AnalyticAt ℂ g y.1.1 ∧ (∀ᶠ y' in 𝓝 y, F y' = g y'.1.1) ∧ F' y = deriv g y.1.1

variable {n : ℕ} {Δ : Seeded n}
section
variable {M e N b η : ℕ} {r : (ℂ ≃+* ℂ) →* GL (Fin n) (ZMod N)} (Λ : Short Δ M e N b η r)
def Int (u : Λ.G → UniversalCover₂ Δ.x → ℂ) : Prop := (∀ g, Hol (u g)) ∧ (∀ g γ y, u g (γ • y) = u (g * Λ.ρ γ) y) ∧
  ∃ Q : ℤ[X][X], Q.Monic ∧ ∀ g y, Q.eval₂ (aeval y.1.1).toRingHom (u g y) = 0
def Tame (s : ℤ[X]) : Prop := ∀ u u' : Λ.G → UniversalCover₂ Δ.x → ℂ, Int Λ u → (∀ g, Der (u g) (u' g)) →
  Int Λ fun g y => (M : ℂ) ^ b * aeval y.1.1 s * u' g y
open Classical in
def Deck : Prop := ∀ (P : MvPolynomial (Λ.G × Λ.G) ℤ) (a : Fin n → ZMod N), ∃ (q : ℤ[X]) (s : ℕ → ℤ), q ≠ 0 ∧ ∀ w, 0 < w.im →
  At (.mk fun j => s j / M ^ j) (Δ.κ w).1.1 (aeval (Δ.κ w).1.1 q * ∑ g ∈ Λ.fin.elems with g.1.1 *ᵥ (fun i => (Δ.δ i : ZMod N)) = a,
    MvPolynomial.aeval (fun k => Λ.h k.1 (k.2 * g) (Δ.κ w)) P)
end

variable (Δ) in
structure Tower (l : ℕ) where
  M : ℕ
  C : ℕ
  M_ne : M ≠ 0
  r : (a : ℕ) → (ℂ ≃+* ℂ) →* GL (Fin n) (ZMod (l ^ a))
  Λ : ∀ a, Short Δ M ((a + 2) ^ C) (l ^ a) ((a + 2) ^ C) a (r a)

def Simple (Δ : Seeded n) : Prop :=
  Submodule.span ℚ (Set.range fun g => (Δ.ρ g).1.map (Int.cast : ℤ → ℚ)) = ⊤

end MumfordTateTateForms.A
