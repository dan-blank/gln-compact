import GaussianModel.FormsAsCovers.HallTheorem.ThickModules.Basic
import GaussianModel.FormsAsCovers.HallTheorem.ThickModules.ClearedDenominators
import GaussianModel.FormsAsCovers.HallTheorem.Main

noncomputable section

namespace FormsAsCovers.Hall

open CategoryTheory Limits GaussianFoundations.Laurent Grand Grand.Variety
open RamanujanBound (len rank rank_action)

variable {K R E V J : Type} [OpField K] [OpField R] [AddCommGroup E] [Module ℚ E] {X : Pads K E} {j : K →ₒ R} {S Q : Set GaussianFoundations.Site}
  {deg : V → Val E → ℝ} {M M' : SecMod X j S deg} {δ ε : ℝ} [Fintype J] {C C' : Type*} [Category C] [Abelian C] [RamanujanBound.SemiLength C]
  [Category C'] [Abelian C'] [RamanujanBound.SemiLength C']

variable (R J C' Q) in
structure Coeffs where
  (src mid tgt : C')
  ρ₀ : R →+* End src
  ρ : R →+* End mid
  ρ₁ : R →+* End tgt
  c : J → (src ⟶ mid)
  c' : J → (mid ⟶ tgt)
  wild (l) : ActsOn ρ₀ ρ Q (c l)
  wild' (l) : ActsOn ρ ρ₁ Q (c' l)

namespace Coeffs

variable (f : Coeffs R J Q C')

def value (A : J → R) : f.src ⟶ f.tgt := ∑ l, f.c l ≫ (f.ρ (A l)).asHom ≫ f.c' l

end Coeffs

end FormsAsCovers.Hall
