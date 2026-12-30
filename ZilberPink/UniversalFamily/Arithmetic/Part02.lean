import ZilberPink.UniversalFamily.Words
import ZilberPink.UniversalFamily.Arithmetic.Part01

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1.AR
open Matrix Complex SiegelZilberPink NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev Mx (r : ℕ) := {p : Fin r × Fin r // p.1 ≤ p.2}
def rt {κ : Type} (x : κ → ℂ) (k : κ × κ) : ℂ := x k.1 / x k.2
def qm (S : Matrix (Fin r) (Fin r) ℚ) (m : Mx r) : ℚ :=
  (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : ℚ) else 0) ⬝ᵥ S *ᵥ fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0
def Sy (𝔲 : Sub r) : Prop := ∀ S ∈ 𝔲, S.IsSymm
def NBm (𝔲 : Sub r) (X : ℝ) (T T' : Pt (g + r)) : Prop := ∃ (𝔮 : Lie ((g + g) + (r + r))) (N : ℕ), (N : ℝ) ≤ X ∧
  HypothesesPart1.Adm 𝔮 (bsum T T') ∧ Sz 𝔮 N ∧
    ∀ T₀ ∈ HypothesesPart1.ws (un g 𝔲) T, ∀ T'' ∈ mixed g r, HypothesesPart1.Adm 𝔮 (bsum T₀ T'') → T'' ∈ HypothesesPart1.ws (mtu 𝔲 T') T'
def IDm (𝔲 : Sub r) (B : ℕ) (T : Pt (g + r)) : Prop := ∃ 𝔫, HypothesesPart1.Nor 𝔫 T ∧ HypothesesPart1.ws 𝔫 T ⊆ HypothesesPart1.ws (mtu 𝔲 T) T ∧
  ¬ HypothesesPart1.ws 𝔫 T ⊆ HypothesesPart1.ws (un g 𝔲) T ∧ Sz 𝔫 B
def Tor (M : ℕ) (𝔲 : Sub r) (T : Pt (g + r)) (O : ValuationSubring ℂ) : Prop :=
  ∃ (χ : Mx r → ℤ) (c : Option (Mx r) → LevelCharacteristic g M), (∀ S ∈ 𝔲, ∑ m, (χ m : ℚ) * qm S m = 0) ∧
    (∀ o c', O.valuation (HypothesesPart1.co M T (o, c')) ≤ O.valuation (HypothesesPart1.co M T (o, c o))) ∧
    O.valuation (∏ m, (HypothesesPart1.co M T (some m, c (some m)) / HypothesesPart1.co M T (none, c none)) ^ χ m) ≠ 1
def Nm (M : ℕ) (𝔲 : Sub r) (T : Pt (g + r)) : Prop := ∃ (s : Finset (Mx r)) (c : Option (Mx r) → LevelCharacteristic g M),
  Function.Bijective (fun (S : 𝔲) (m : s) => qm S.1 m.1) ∧ HypothesesPart1.co M T (none, c none) ≠ 0 ∧
    ∀ m ∈ s, HypothesesPart1.co M T (some m, c (some m)) = HypothesesPart1.co M T (none, c none)
def NoArc (𝔲 : Sub r) (V : Set (Pt (g + r))) (p : Pt (g + r)) : Prop := ∀ T : ℂ → Pt (g + r), MArc T → T 0 = p →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → RkLe 1 (ent T) → ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ HypothesesPart1.ws (un g 𝔲) p
def Pts (M : ℕ) (T : Pt (g + r)) (k : Fld) (y : Kx g r M × Kx g r M → k) : Prop :=
  T ∈ mixed g r ∧ zt M ∈ k ∧ ∀ i, (y i : ℂ) = rt (HypothesesPart1.co M T) i

end HypothesesPart1.AR
