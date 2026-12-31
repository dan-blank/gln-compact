import GaussianModel.FormsAsCovers.Bounds.FieldMixtures.EigenvalueGenerators
import GaussianModel.FormsAsCovers.Bounds.FieldMixtures.Realisation
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.GeneratedSubfields

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Bound.Field

open CategoryTheory Limits GaussianFoundations.Laurent Grand Grand.Variety Hall
open GaussianFoundations (Site)
open RamanujanBound (len rank SemiLength Length IsHard)
open QuaternionForms (NRing)

variable {K R 𝔄 E V J ι κ : Type} [OpField K] [OpField R] [NRing 𝔄] [AddCommGroup E] [Module ℚ E] [Fintype J] {C C' : Type*} [Category C] [Abelian C] [SemiLength C]
  [Category C'] [Abelian C'] [SemiLength C'] {X : C} {Z : C'} {W : Words K 𝔄} {ρ : 𝔄 →+* End X} {Y : Pads K E} {S Q : Set Site} {deg : V → Val E → ℝ} {u v w : V}
  {D : Val E → ℝ} {t δ ε : ℝ} {s : J → Y.Lim} {ω : ι → End X}

theorem mixed_comp (i : κ → ι) (g f) : mixed ρ (fun k => ω (i k)) g f = mixed ρ ω g (FreeRing.map (Sum.map id i) f) := by
  rw [← RingHom.comp_apply]; congr 1
  exact FreeRing.hom_ext (by rintro (a | i) <;> simp)

variable (M M' : Letter Y W S deg)

variable {M M'} [IsHard (GaussianFoundations.Laurent.lin K)] (mix : IsMixture ρ) (wild : IsWild ρ Q ω) (dQ : Disjoint S Q) (dom : M.Dominates ρ M' w)
  (pad : ∀ l, Padded Y D t δ (s l)) (lo : t • Y.H ≤ deg v - deg u) (hi : D + t • Y.H ≤ deg w - deg u) (pos : 0 < ε)
include mix wild dQ dom pad lo hi pos

end FormsAsCovers.Bound.Field
