import GaussianModel.Foundations.Statement.ChargedCategory
import GaussianModel.Foundations.ChargedBits.Main

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Equiv Finsupp Lin.Sub Statement
variable {K : Type} [Field K] [NumberField K] {Γ : Rules} {L : Lin} [World L] {I : Finset Site} {γ δ : Perm (Site → Bool)}

theorem isGate_inv (h : IsGate ↑I γ) : IsGate ↑I γ⁻¹ := ⟨fun x b m => by simpa using (h.writes (γ⁻¹ x) b m).symm, fun x y e b m => by
  have : γ (I.piecewise (γ⁻¹ x) y) = y := funext fun b => by
    by_cases m : b ∈ I
    · simpa [← e b m] using h.reads (I.piecewise (γ⁻¹ x) y) (γ⁻¹ x) (by simp +contextual) b m
    · simp [h.writes _ b m, m]
  rw [← this]; simp [Finset.mem_coe.1 m]⟩

namespace Action
variable (ρ : Action Γ L) (O : Operators K Γ)

theorem perm_swap_le {ι : Type} [Finite ι] (O : Operators K Γ) {X Y : L.Sub ι} {a b} (h : ∀ x ∈ X, (fun i => ρ.op (Γ.swap a b) (x i)) ∈ Y) :
    perm (swap a b) X ≤ Y :=
  let u := ρ.auto (O.const_swap a b) (O.const_swap a b) (O.swap_swap a b) (O.swap_swap a b)
  u.emb_eq ((ρ.isGraph _).sends.1 (ρ.swaps a b X)) (by simp) ▸ u.emb_le.2 h

theorem perm_fixed (g : Perm Site) (ξ : Site →₀ ℝ) (t) : perm g (ρ.fixed (O.e ξ t)) = ρ.fixed (O.e (ξ.equivMapDomain g) t) := by
  have le (g : Perm Site) (ξ : Site →₀ ℝ) : perm g (ρ.fixed (O.e ξ t)) ≤ ρ.fixed (O.e (ξ.equivMapDomain g) t) := by
    obtain ⟨h, l, e⟩ := exists_swaps g (fun h => perm h (ρ.fixed (O.e ξ t)) ≤ ρ.fixed (O.e (ξ.equivMapDomain h) t))
      (by rw [perm_one, Perm.one_def, equivMapDomain_refl]) (fun a b h _ _ l => by
        rw [perm_mul, Perm.mul_def, equivMapDomain_trans]
        exact ((perm _).mono l).trans (ρ.perm_swap_le O (ρ.maps_fixed (O.swap_e ..)))) ξ.support
    rwa [On.congr (X := ρ.fixed _) (Class.comap _ (ρ.on_graph (O.const_e ξ t).1)) fun s m => e s (.inl m), equivMapDomain_eq_mapDomain,
      mapDomain_congr fun s m => e s (.inl m), ← equivMapDomain_eq_mapDomain] at l
  exact eq_of_le_of_rk_le (le g ξ) (by simpa [← equivMapDomain_trans] using rk_mono (le g.symm (ξ.equivMapDomain g)))

theorem perm_graph (g : Perm Site) (h : IsGate ↑I γ) (copy : ∀ x, δ x ∘ g = γ (x ∘ g)) : perm g (ρ.graph (O.gate γ)) = ρ.graph (O.gate δ) := by
  obtain ⟨k, l, e⟩ := exists_swaps g (fun k => perm k (ρ.graph (O.gate γ)) ≤ ρ.graph (O.gate (bits k * γ * (bits k)⁻¹))) (by simp) (fun a b k _ _ l => by
    rw [perm_mul]
    refine ((perm _).mono l).trans (ρ.perm_swap_le O fun x m => ?_)
    rw [ρ.isGraph] at m ⊢
    have := O.swapConjGate (I := I.image k) (γ := bits k * γ * (bits k)⁻¹) a b (by simpa using isGate_conj_bits h k)
    rw [← m, show bits (swap a b * k) * γ * (bits (swap a b * k))⁻¹ = bits (swap a b) * (bits k * γ * (bits k)⁻¹) * (bits (swap a b))⁻¹ from rfl]
    simpa using congr(ρ.op $this (x (.inl ()))).symm) I
  have e s (m : s ∈ I) := e s (.inl m)
  have : bits k * γ * (bits k)⁻¹ = δ := by
    ext x s
    obtain ⟨s, rfl⟩ := g.surjective s
    refine Eq.trans (?_ : γ (x ∘ k) (k.symm (g s)) = _) (congrFun (copy x) s).symm
    by_cases m : s ∈ I
    · rw [← e s m, symm_apply_apply]; exact h.reads _ _ (fun b m => congrArg x (e b m)) s m
    · rw [h.writes _ s m, h.writes _ _ fun i => m (by have := e _ i; simp at this; rwa [this])]; simp
  rw [this, On.congr (ρ.on_graph (O.const_gate h).1) e] at l
  exact eq_of_le_of_rk_le l (by simp [(ρ.isGraph _).rk_eq])

end Action

end GaussianFoundations.TestsBoundedBy
