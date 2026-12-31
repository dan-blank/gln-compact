import AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs

open Complex Matrix

namespace MumfordTateTateForms

variable {g n : ℕ}

def IsHodgeMatrix (b : Fin n → Fin g → ℂ) (z : ℂ) (h : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ j, z • b j = ∑ i, h i j • b i

noncomputable abbrev Qb : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

def Inert {p : ℕ} [Fact p.Prime] (ι : Qb →+* PadicAlgCl p) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ x y : Qb, (y : ℂ) = σ x → ‖ι x‖ ≤ 1 → ‖ι y - ι x‖ < 1

def Cont {F : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime] (c : (ℂ ≃ₐ[F] ℂ) →* ℤ_[p]ˣ) : Prop :=
  ∀ ν : ℕ, ∃ F' : IntermediateField ℚ ℂ, FiniteDimensional ℚ F' ∧
    ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F', γ z = z) → PadicInt.toZModPow ν (c γ : ℤ_[p]) = 1

def ev {S J : Type} [CommRing S] [Fintype J] [DecidableEq J] (w : (J → Fin n) → S)
    (v : Matrix (Fin n) (Fin n) S) (I : J → Fin n) : S :=
  ∑ i : J → Fin n, w i * ∏ s, v (i s) (I s)

def der {S J : Type} [CommRing S] [Fintype J] [DecidableEq J] (X : Matrix (Fin n) (Fin n) S)
    (w : (J → Fin n) → S) (I : J → Fin n) : S :=
  ∑ s, ∑ a, w (Function.update I s a) * X a (I s)

structure Eigen (b : Fin n → Fin g → ℂ) (a : Matrix (Fin g) (Fin g) ℂ)
    (α : Matrix (Fin n) (Fin n) ℤ) where
  v : Matrix (Fin n) (Fin n) Qb
  lam : Fin n → Qb
  Φ : Finset (Fin n)
  det : v.det ≠ 0
  inj : Function.Injective lam
  eig : α.map (↑) * v = v * diagonal lam
  mem : ∀ i j, v i j ∈ IntermediateField.adjoin ℚ (Set.range lam)
  char : a.charpoly = ∏ i ∈ Φ, (Polynomial.X - Polynomial.C (lam i : ℂ))
  hodge : ∀ z h, IsHodgeMatrix b z h → h.map ((↑) : ℝ → ℂ) * v.map (↑)
    = v.map (↑) * diagonal fun i => if i ∈ Φ then z else (starRingEnd ℂ) z

end MumfordTateTateForms
