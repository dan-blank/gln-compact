import ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.PadicPeriods.SenTheorem
noncomputable section
namespace ArtinSoluble.D.Local
open PadicHodge (Γ Qp)
open R.Setting.Aux
variable {p : ℕ} [hp : Fact p.Prime] (D : Fields p) {g c : 𝔾 p}

theorem g₀_notMem_E : D.g₀ ∉ D.E.E := D.g₀_notMem

structure IsAnti (l : 𝔾 p → ℤ_[p]) : Prop where
  mul : ∀ a ∈ D.𝔨, ∀ b ∈ D.𝔨, l (a * b) = l a + l b
  cont : ContinuousOn l D.𝔨
  fixed : ∀ g, toAbsoluteGalois p g = 1 → l g = 0
  unr : ∀ w ∉ pPlaces p, ∀ g ∈ D.𝔨, g ∈ w.I → l g = 0
  anti : ∀ c ∈ D.F, c ∉ D.E.E → ∀ g ∈ D.𝔨, l (c * g * c⁻¹) = -l g

def wtAt (l : 𝔾 p → ℤ_[p]) (g : 𝔾 p) : Qp p := P.wtHom (fun s => zq (l (g * D.loc s * g⁻¹))) 1

namespace IsAnti
variable {D} {l : 𝔾 p → ℤ_[p]} (h : IsAnti D l)
include h

theorem conj (hc : c ∈ D.𝔨) (hg : g ∈ D.𝔨) : l (c * g * c⁻¹) = l g := by
  rw [h.mul _ (mul_mem hc hg) _ (inv_mem hc), add_comm, ← h.mul _ (inv_mem hc) _ (mul_mem hc hg), inv_mul_cancel_left]

end IsAnti

structure Crit where
  k : ℕ
  l : Fin k → 𝔾 p → ℤ_[p]
  anti : ∀ i, IsAnti D (l i)
  ξ : P.Chars p (Fin k)

variable {D}

namespace Crit
variable (X : Crit D)

def π : D.GK →ₜ* Multiplicative (Fin X.k → ℤ_[p]) :=
  ⟨.mk' (fun g => .ofAdd (X.l · g)) fun a b =>
    congrArg Multiplicative.ofAdd (funext fun i => (X.anti i).mul _ (K_le_𝔨 D a.2) _ (K_le_𝔨 D b.2)),
    continuous_ofAdd.comp (continuous_pi fun i =>
      (X.anti i).cont.comp_continuous continuous_subtype_val fun g => K_le_𝔨 D g.2)⟩

def wt (g : 𝔾 p) : Qp p := 2⁻¹ + ∑ i, P.padicLogarithm (X.ξ (.ofAdd (Pi.single i 1)) : Qp p) * wtAt D (X.l i) g

end Crit

variable (D)

end ArtinSoluble.D.Local
