import AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Defs
import AbelianVarieties.MumfordTate.TateForms.EllipticCurves.Frobenius.LegendreStatements

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG

namespace Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (Φ : Raw K₀ n g)
variable {p l k : ℕ} [Fact p.Prime] [Fact l.Prime] (io : ℂ →+* ℂ_[p]) (K : IntermediateField ℚ ℂ)
variable (l) in
def Class (z : Fin n → ℂ) (e : TensorCoordinates₂ g k ℤ) : Prop := z ∈ Φ.T ∧ Φ.fld z ≤ K ∧ (∀ s, Φ.deRhamFormOfTensor e s z ∈ K) ∧
  ∀ (σ : ℂ ≃ₐ[K] ℂ) (γ : Mx g ℤ_[l]) (c : ℤ_[l]), Φ.Sends (fun F => σ (F z)) (fun F => F z) γ →
    γᵀ * Φ.E.map (↑) * γ = c • Φ.E.map (↑) → act γ e = c ^ k • act 1 e
def Frob {J : Type} (z : J → Fin n → ℂ) (e : J → TensorCoordinates₂ g k ℤ) : Prop := ∃ C₀, ∀ m : ℕ, ∃ C : ℕ, ∀ (q : ℕ) [Fact q.Prime]
  (j : ℂ →+* ℂ_[q]), C ≤ q → (∀ c ∈ K, j c ∈ Set.range (algebraMap ℚ_[q] ℂ_[q])) → (∀ i, Φ.Slow j C₀ (z i)) ∧
  ∃ (φ : Mx g (MvPolynomial (Option (Fin n)) ℤ)) (δ : MvPolynomial (Option (Fin n)) ℤ),
    δ.totalDegree ≤ C * q ∧ (∀ s t, (φ s t).totalDegree ≤ C * q) ∧ ∀ i x, Φ.Near j (z i) x →
      let ev := MvPolynomial.aeval (R := ℤ) fun s : Option (Fin n) => s.elim (Φ.val j (z i) x Φ.a) x
      let f := fun x s => Φ.val j (z i) x (Φ.deRhamFormOfTensor (e i) s)
      ‖ev δ‖ = 1 ∧ (∃ ψ : Mx g ℂ_[q], (∀ s t, ‖ψ s t‖ ≤ 1) ∧ ψ * φ.map ev = (q : ℂ_[q]) • 1) ∧
        ‖slotwiseTensorAction (fun _ => (ev δ)⁻¹ • φ.map ev) (f (x ^ q)) - (q : ℂ_[q]) ^ k • f x‖ ≤ ‖f (x ^ q)‖ / q ^ m
variable (l) in
def Seeded (z : Fin n → ℂ) (e : TensorCoordinates₂ g k ℤ) : Prop := Φ.Class l K z e ∧ ∃ (p' : ℕ) (_ : Fact p'.Prime) (j : ℂ →+* ℂ_[p'])
  (y₀ : Fin n → ℂ) (s : ℕ) (y : Fin s → Fin n → ℂ) (c : Fin s → TensorCoordinates₂ g k ℤ) (γ : Fin s → Mx g ℤ_[l]),
  y₀ ∈ Φ.T ∧ Φ.fld y₀ ≤ K ∧ Φ.Good j y₀ ∧
  (∀ i, Φ.Class l K (y i) (c i) ∧ Φ.Near j (y i) (j ∘ Φ.y y₀) ∧ Φ.val j (y i) (j ∘ Φ.y y₀) Φ.a = j (Φ.a y₀) ∧
    Φ.Sends (Φ.val j (y i) (j ∘ Φ.y y₀)) (fun F => j (F y₀)) (γ i)) ∧
  Submodule.span ℚ_[l] (Set.range fun i t => (act (γ i) (c i) t : ℚ_[l])) = ⊤ ∧
  Submodule.span ℂ_[p'] (Set.range fun i t => Φ.val j (y i) (j ∘ Φ.y y₀) (Φ.deRhamFormOfTensor (c i) t)) = ⊤ ∧
  Φ.Frob K (fun i : Option _ => i.elim z y) fun i => i.elim e c
variable (l) in
def PeriodBoundDef1 (z : Fin n → ℂ) (e : TensorCoordinates₂ g k ℤ) : Prop := Φ.Class l K z e ∧ ∃ (p' : ℕ) (_ : Fact p'.Prime) (j : ℂ →+* ℂ_[p'])
  (y₀ : Fin n → ℂ) (s : ℕ) (y : Fin s → Fin n → ℂ) (c : Fin s → TensorCoordinates₂ g k ℤ) (γ : Fin s → Mx g ℤ_[l]),
  p' ≠ 2 ∧ y₀ ∈ Φ.T ∧ Φ.fld y₀ ≤ K ∧ Φ.Good j y₀ ∧
  (∀ i, Φ.Class l K (y i) (c i) ∧ Φ.Near j (y i) (j ∘ Φ.y y₀) ∧ Φ.val j (y i) (j ∘ Φ.y y₀) Φ.a = j (Φ.a y₀) ∧
    Φ.Sends (Φ.val j (y i) (j ∘ Φ.y y₀)) (fun F => j (F y₀)) (γ i)) ∧
  Submodule.span ℚ_[l] (Set.range fun i t => (act (γ i) (c i) t : ℚ_[l])) = ⊤ ∧
  Submodule.span ℂ_[p'] (Set.range fun i t => Φ.val j (y i) (j ∘ Φ.y y₀) (Φ.deRhamFormOfTensor (c i) t)) = ⊤ ∧
  Φ.Frob K (fun i : Option _ => i.elim z y) fun i => i.elim e c
variable {Φ io K}
theorem Good.ne_two {z} (h : Φ.Good io z) (two : 2 ∣ Φ.b) : p ≠ 2 := fun e => h.1 (e ▸ two)
theorem Seeded.odd {z} {e : TensorCoordinates₂ g k ℤ} (h : Φ.Seeded l K z e) (two : 2 ∣ Φ.b) : Φ.PeriodBoundDef1 l K z e :=
  let ⟨a, p', i, j, y₀, s, y, c, γ, b⟩ := h
  ⟨a, p', i, j, y₀, s, y, c, γ, b.2.2.1.ne_two two, b⟩
end Raw
open Raw

def pow {g : ℕ} (e : TensorCoordinates₂ g 1 ℤ) (k : ℕ) : TensorCoordinates₂ g k ℤ := fun s =>
  ∏ t : Fin k, e fun u => s ⟨2 * t + u, by have := t.2; have := u.2; omega⟩
end MumfordTateTateForms.LG
