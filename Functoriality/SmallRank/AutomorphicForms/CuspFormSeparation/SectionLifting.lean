import Functoriality.SmallRank.PadicGroups.LocalSections.OpenCell
import Functoriality.SmallRank.LFunctions.LocalSections.SphericalLine
import Functoriality.SmallRank.PadicGroups.LocalSections.SphericalProperties
import Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.SymmetricSquareGammaFactor
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E1
open AdelicSymplecticBasics
open LA
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ) {𝔣 : Fam n v} {Λ : 𝔣.Lam}
def Cell (m : ℕ) (κ g : Sp n (Fv F v)) : Prop :=
  ∃ a b, ∃ κ' ∈ {κ' | κ⁻¹ * κ' ∈ Kvc n v m}, g = mS a * nS b * κ'
end SymplecticTransfer.E1
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E1
open AdelicSymplecticBasics
open LA LocalZetaIntegrals LocalFactorsTheory
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 𝔤 : Fam n v} {Λ : 𝔣.Lam} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {θ : ℝ}
theorem far {σ : Type} [Fintype σ] (z : σ → ℂ) (Y : ℝ) : ∃ X : ℝ, ∀ s : ℂ,
    (X < 1 * s.re → ∀ i, Y < (z i + s).re) ∧ (X < -1 * s.re → ∀ i, Y < (-(z i + s)).re) := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => |(z i).re|).bddAbove
  refine ⟨C + Y, fun s => ⟨fun h i => ?_, fun h i => ?_⟩⟩ <;>
  · have := abs_le.1 (hC ⟨i, rfl⟩)
    simp only [Complex.add_re, Complex.neg_re]
    linarith [this.1, this.2]
theorem cancel1 {A f g : ℂ → ℂ} (hA : Differentiable ℂ A) (h0 : ∃ s, A s ≠ 0) (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : ∀ s, A s * f s = A s * g s) (s) : f s = g s := by
  by_contra hs
  exact LF.mul_ne hA (hf.sub hg) h0 ⟨s, sub_ne_zero.2 hs⟩ (funext fun s => by simp [mul_sub, h])
theorem pqM (C : Ctx M 𝒲 Λ θ) {κ : Type} (s : Finset κ) {ρ : κ → 𝔣.Z → ℂ} {g : κ → _}
    (h : ∀ l, Laurent (qv v) (ρ l) ∧ FlatSec M 𝔣 true (g l)) {W} (hW : W ∈ 𝒲) (Φ) :
    ∃ P Q, Laurent (qv v) P ∧ Laurent (qv v) Q ∧ ∀ z, -z ∈ shiftedOrthantTubeDomain _ θ → Q z ≠ 0 ∧
      (∑ l ∈ s, ρ l z * VectorSectionZeta M 𝔣 Λ true W Φ (g l) z) * Q z = P z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, _, Laurent.const 0, Laurent.const 1, fun _ _ => by simp⟩
  | insert i s hi ih =>
    obtain ⟨P, Q, hP, hQ, e⟩ := ih
    obtain ⟨-, -, P', Q', hP', hQ', e'⟩ := C.za true W hW Φ _ (h i).2
    have hq := one_lt_residueCard₇ v
    refine ⟨_, _, (((h i).1.mul (LC.laurent_comp_neg₂ hq hP')).mul hQ).add (hP.mul (LC.laurent_comp_neg₂ hq hQ')),
      hQ.mul (LC.laurent_comp_neg₂ hq hQ'), fun z hz => ⟨mul_ne_zero (e z hz).1 (e' _ hz).1, ?_⟩⟩
    rw [Finset.sum_insert hi, ← (e z hz).2, ← (e' _ hz).2]
    simp only [sgn, if_true, neg_neg]; ring
theorem gamma_line (C : Ctx M 𝒲 Λ θ) {a b} (hG : IsGamma M 𝔣 𝒲 Λ a b) {f D m} {ρ : Fin m → 𝔣.Z → ℂ} {g}
    (hf : FlatSec M 𝔣 false f) (hM : IsIntertwiningExpansion M 𝔣 Λ false f D ρ g) {W} (hW : W ∈ 𝒲) (Φ) {z : 𝔣.Z} {c}
    (hc : ∀ s : ℂ, VectorSectionZeta M 𝔣 Λ false W Φ f (fun i => z i + s) = c) : ∃ X : ℝ, ∀ s : ℂ, X < -1 * s.re →
      b (fun i => z i + s) * Zeta M W Φ (fun x y => WhittakerLinearCombination Λ ρ g (fun i => z i + s) x (signedDualTwist true y)) =
        a (fun i => z i + s) * D (fun i => z i + s) * c := by
  have hq := one_lt_residueCard₇ v
  obtain ⟨la, lb, -, -, η, hη, fe⟩ := hG
  obtain ⟨-, -, P, Q, lP, lQ, E⟩ := C.za false W hW Φ f hf
  obtain ⟨R, S, lR, lS, E'⟩ := pqM C Finset.univ hM.2.2.1 hW Φ
  have key := laurent_eq_of_eqOn_open hq ((lb.mul lR).mul lQ) (((la.mul hM.1).mul lP).mul lS) (strip_open _)
    (strip_ne (lt_min hη (by linarith [C.lt] : 0 < 1 / 2 - θ))) fun w hw => by
      have h2 := strip_eq (σ := Fin 𝔣.β.r) θ ▸ strip_mono (min_le_right _ _) hw
      have h3 := fe W hW Φ f D m ρ g hf hM w (strip_mono (min_le_left _ _) hw)
      have h4 : VectorSectionZeta M 𝔣 Λ false W Φ f w * Q w = P w := (E w h2.1).2
      rw [← h4, ← (E' w h2.2).2]
      linear_combination S w * Q w * h3
  obtain ⟨X, hX⟩ := far z (-1 / 2 + θ)
  have pq := LF.eq_of_half (ldiff hq lP z) ((ldiff hq lQ z).const_mul c) 1 X one_ne_zero fun s hs => by
    rw [← hc s]; exact (E _ ((hX s).1 hs)).2.symm
  have k2 := cancel1 (ldiff hq lQ z) ⟨(X + 1 : ℝ), (E _ ((hX _).1 (by simp))).1⟩ (ldiff hq (lb.mul lR) z)
    (ldiff hq (((la.mul hM.1).mul (Laurent.const c)).mul lS) z) fun s => by
      have h1 := key fun i => z i + s
      rw [congrFun pq s] at h1
      linear_combination h1
  refine ⟨X, fun s hs => ?_⟩
  have ht : -(fun i => z i + s) ∈ shiftedOrthantTubeDomain _ θ := (hX s).2 hs
  rw [whittakerLinearCombination_eq_sum, Zeta_sum C.h21 C.wm hW Φ _ fun l => by
    have := (C.fl.2.2.2.2.2.2 Λ C.jac).1 true _ _ ((hM.2.2.1 l).2.1 fun i => z i + s)
    exact ⟨this.1, this.2, fun W hW Φ => (C.za true W hW Φ _ (hM.2.2.1 l).2).1 _ ht⟩]
  refine mul_right_cancel₀ (E' _ ht).1 ?_
  rw [← k2 s, ← (E' _ ht).2, mul_assoc]; rfl
end SymplecticTransfer.E1
end
end
