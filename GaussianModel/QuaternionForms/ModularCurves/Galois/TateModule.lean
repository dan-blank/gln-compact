import GaussianModel.QuaternionForms.ModularCurves.Galois.CohomologyLattice
import GaussianModel.QuaternionForms.ModularCurves.Galois.Valuations

noncomputable section
namespace QuaternionForms.Modular
open CongruenceSubgroup Finset Filter Topology Matrix
open GaussianFoundations.Motives (GalQ Qbar IsFrobenius InInertia)

variable {N r ℓ n p : ℕ} [Fact ℓ.Prime]

def padicAdditiveCharacter (n : ℕ) : AddChar ℤ_[ℓ] ℂ := ZMod.stdAddChar.compAddMonoidHom (PadicInt.toZModPow n).toAddMonoidHom

variable [NeZero N] {χ χ' : Gamma0 N → ℂ}

theorem Conj.exists_algebraic {σ} (c : Conj σ χ χ') : ∃ w w', Has χ w ∧ Has χ' w' ∧ ex w' = mapCoeff σ (ex w) ∧ ∀ α, ∃ x, embed x = (ex w).coeff α := by
  have ⟨_, _, h, _⟩ := c
  obtain ⟨w, h, fin⟩ := h.exists_finite
  obtain ⟨w', k, e⟩ := c.exists_has h
  exact ⟨w, w', h, k, e, fun α => exists_embed <| algebraic_of_finite ((fin.image (·.coeff α)).subset (Set.range_subset_iff.2 fun σ => ⟨_, ⟨σ, rfl⟩, rfl⟩))⟩

theorem Conj.congr {σ τ} (c : Conj σ χ χ') (e : ∀ x, σ (embed x) = τ (embed x)) : Conj τ χ χ' :=
  let ⟨w, w', h, k, c, a⟩ := c.exists_algebraic; ⟨w, w', h, k, by ext α; obtain ⟨x, a⟩ := a α; simp [c, ← a, e]⟩

theorem Conj.eventually {g} (c : Conj (extend g) χ χ') : ∀ᶠ g in 𝓝 g, Conj (extend g) χ χ' := by
  have ⟨_, _, h, _⟩ := c
  obtain ⟨w, h, fin⟩ := h.exists_finite
  obtain ⟨w', k, e⟩ := c.exists_has h
  have this (F : Ser) : ∀ᶠ g in 𝓝 g, mapCoeff (extend g) (ex w) = F → ex w' = F := by
    by_cases n : ex w' = F; · simp [n]
    obtain ⟨α, n⟩ := Function.ne_iff.1 (mt HahnSeries.ext n)
    obtain ⟨x, a⟩ := exists_embed (z := (ex w).coeff α) <|
      algebraic_of_finite ((fin.image (·.coeff α)).subset (Set.range_subset_iff.2 fun σ => ⟨_, ⟨σ, rfl⟩, rfl⟩))
    filter_upwards [(GaussianFoundations.Motives.GalQ.isOpen_apply x (g x)).mem_nhds rfl] with g' (q : g' x = g x) f
    simp [e, ← f, ← a, q] at n
  exact (fin.eventually_all.2 fun F _ => this F).mono fun g q => ⟨w, w', h, k, q _ ⟨(exists_extend g).choose, rfl⟩ rfl⟩

namespace Frame
variable (B : Frame N r) {x y : Fin r → ℤ_[ℓ]}

def char (n : ℕ) (x : Fin r → ℤ_[ℓ]) : Gamma0 N → ℂ := B.torus (padicAdditiveCharacter n ∘ x)

def hecke (t : Gamma0 N → Option (Fin p) → Gamma0 N) : Matrix (Fin r) (Fin r) ℤ := .of fun k j => ∑ i, B.coord (t (B.loop k) i) j

end Frame
end QuaternionForms.Modular
