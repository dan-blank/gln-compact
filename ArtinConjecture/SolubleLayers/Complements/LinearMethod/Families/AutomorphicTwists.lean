import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicCharacters
import ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam
open Z (Form)
open Polynomial Pointwise
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {G G₁ : Subgroup GQ} {χ ψ : GQ → ℂ_[p]} {k l : GQ → ℤ}
  {π π₁ : Form} {S : Set QPlace} {t : Bool} {per : ℤ → ℂ_[p]}

theorem Aut.of_isTwist (hG : π.G ≤ B.E) (h : HasWt B π.G χ k) (t : π.IsTwist B.ι χ π₁) :
    π₁.N = π.N ∧ ∀ g, π₁.wt g = (π.wt g).image (· + k g) := by
  obtain ⟨π', t', n, w⟩ := Z.PadicHeckeCharacter.exists_twist (B := B.toZ) π h
  obtain ⟨a, b, -⟩ := Partner.locWell.2.2.2 _ _ 1 (tc (t'.field.trans_le hG)) (Z.PartialLFunctionIdentity.isConj t' t ⟨by simp, by simp⟩ (by simp))
  exact ⟨b.trans n, fun g => by rw [a, mul_one, w]⟩

theorem Aut.critical (hπ : IsBasic B W π) (h : HasWt B π.G χ k) (hk : Crit B W t k) : (twist B π χ).Critical (type B t) := fun g => by
  simp only [(of_isTwist hπ.le_E h (isTwist h)).2, hπ.wt, Basic.weights, Finset.forall_mem_image, Basic.wt, ← Nat.cast_mul]
  intro j _
  have : j * W.κ ≤ 2 * W.top := (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.2)).trans_eq (mul_assoc 2 W.b _)
  exact ⟨fun _ => by_contra fun n => by have := hk.2 g n; omega, fun m => by have := hk.1 g m; omega⟩

section
variable (hG : π.G ≤ B.E) (h : HasWt B π.G χ k)
include hG h
theorem twist_N : (twist B π χ).N = π.N := (Aut.of_isTwist hG h (Aut.isTwist h)).1
theorem twist_wt (g : GQ) : (twist B π χ).wt g = (π.wt g).image (· + k g) := (Aut.of_isTwist hG h (Aut.isTwist h)).2 g
theorem twist_H {v : QPlace} (hv : v.char ≠ p) (u : ∀ i ∈ π.G, i ∈ v.I → χ i = 1) {φ : GQ} (hφ : Z.IsFrob π.G v φ) :
    (twist B π χ).H B.ι v = (π.H B.ι v).comp (C (χ φ) * X) := by
  obtain ⟨-, ν, -, -, e⟩ := (Z.PadicHeckeCharacter.isAlg_iff (B := B.toZ)).1 h
  obtain ⟨z, hz⟩ := (IsIso.out (B := B) (χ φ)).2 ⟨ν φ, (e φ hφ.1).symm⟩
  obtain ⟨_, _, -, -, c⟩ := Partner.cuspForm_hypothesis_holds Partner.locWell p B.toZ IsIso.out π v hG hv
  simp [Form.H, (c χ _ φ z (Aut.isTwist h) u hφ hz).1, Polynomial.map_comp, hz]
end

variable (hπ : IsBasic B W π)
include hπ

variable (h : HasWt B π.G χ k) (hk : Crit B W t k) (hS : IsLev p π.G S)
include h hk hS

end ArtinSoluble.L.Fam
