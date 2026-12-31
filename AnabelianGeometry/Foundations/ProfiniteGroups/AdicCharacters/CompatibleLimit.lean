import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.LAdicLimit

noncomputable section

namespace PadicSections
namespace G
namespace PadicLimitCharacter

open AdicLimitOfResidues

variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G]

def Compat (δ : (c : ℕ) → G →* Multiplicative (ZMod (l ^ (c + 1)))) : Prop :=
  ∀ c σ, ZMod.castHom (pow_dvd_pow l (Nat.le_succ (c + 1))) (ZMod (l ^ (c + 1)))
    (Multiplicative.toAdd (δ (c + 1) σ)) = Multiplicative.toAdd (δ c σ)

def compatibleCharacterLimitValue (δ : (c : ℕ) → G →* Multiplicative (ZMod (l ^ (c + 1)))) (hδ : Compat δ) (σ : G) : ℤ_[l] :=
  seqLim l (fun c => Multiplicative.toAdd (δ c σ)) (fun c => hδ c σ)

theorem toZModPow_compatibleCharacterLimitValue (δ : (c : ℕ) → G →* Multiplicative (ZMod (l ^ (c + 1)))) (hδ : Compat δ)
    (σ : G) (c : ℕ) : PadicInt.toZModPow (c + 1) (compatibleCharacterLimitValue δ hδ σ) = Multiplicative.toAdd (δ c σ) :=
  toZModPow_seqLim l _ _ c

def lim (δ : (c : ℕ) → G →* Multiplicative (ZMod (l ^ (c + 1)))) (hδ : Compat δ) :
    G →* Multiplicative ℤ_[l] where
  toFun σ := Multiplicative.ofAdd (compatibleCharacterLimitValue δ hδ σ)
  map_one' := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    congr 1
    refine eq_of_toZModPow_succ l fun c => ?_
    rw [toZModPow_compatibleCharacterLimitValue, map_one, map_zero]
    rfl
  map_mul' σ τ := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
    congr 1
    refine eq_of_toZModPow_succ l fun c => ?_
    simp only [toAdd_ofAdd, map_add, toZModPow_compatibleCharacterLimitValue, map_mul]
    rfl

end PadicLimitCharacter
end G
end PadicSections
