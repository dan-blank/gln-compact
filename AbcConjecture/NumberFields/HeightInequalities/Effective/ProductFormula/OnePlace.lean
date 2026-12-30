module
public import AbcConjecture.NumberFields.Vojta.Effective.ProductFormula.RationalFunctions
public import AbcConjecture.NumberFields.Vojta.Effective.Bound.Lemmas

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Gate
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcVojtaHyperbolicity AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.V.Rational
open AbcNumberFields.UniformInequality (lh lD)
open Fintype (card)

namespace MasterOWithOf

theorem dLe_one_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ} (h : k ≤ k') :
    weightedDegreeLE p (fun _ : ν => n) K 1 (k : ℝ) ≤ weightedDegreeLE p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_dLe.2 fun b hb => (mem_dLe.1 hQ b hb).trans (Nat.cast_le.2 h)

theorem null₀_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : Pt p κ (O K fun _ : ι => n)) (h : k ≤ k') : null₀ p K n k r ≤ null₀ p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (dLe_one_mono h))

theorem killable_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : Killable p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    Killable p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, hH0, hHh, hH⟩ := h
  refine ⟨𝒳, h1.trans (dLe_one_mono hk), h2, fun Q hQ => ?_, H, hH0, hHh,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (null₀_mono _ hk) _) (dLe_one_mono hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, dLe_one_mono hk hB, SetLike.le_def.1 (mul_le_mul' (null₀_mono _ hk) (dLe_one_mono hk)) hB'⟩

theorem bounded_mono {g g' : ℕ} {ν : Type} {P : MvPolynomial ν ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end MasterOWithOf

end AbcNumberFields.V.EffectiveHeightInequalities.Gate
