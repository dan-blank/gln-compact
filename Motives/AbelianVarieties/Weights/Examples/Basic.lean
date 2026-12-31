import Motives.Weights.Statement

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Weights.Examples
open Weights.Statement NumberField Filter Polynomial Topology

theorem exists_ι (ℓ : ℕ) [Fact ℓ.Prime] (M : Type) [Field M] [NumberField M] : Nonempty (M →+* PadicAlgCl ℓ) :=
  inferInstance

open Cardinal in
theorem exists_j (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (PadicAlgCl ℓ →+* ℂ) := by
  have h1 : #ℚ_[ℓ] = 𝔠 := by
    refine le_antisymm ?_ (continuum_le_cardinal_of_nontriviallyNormedField _)
    refine (mk_quotient_le.trans (mk_subtype_le _)).trans ?_
    simp
  have h2 : #(PadicAlgCl ℓ) = 𝔠 := by
    refine le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] _).trans ?_)
      (h1 ▸ mk_le_of_injective (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective)
    exact max_le h1.le aleph0_le_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := PadicAlgCl ℓ) (L := ℂ)
    (h2 ▸ aleph0_lt_continuum) (Cardinal.eq.1 (h2.trans mk_complex.symm))
  exact ⟨e⟩

def prime : Place ℚ ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv

theorem eq_of_mem {R : Type} [CommRing R] {P : Ideal R} (hP : P.IsPrime) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : ↑p ∈ P) (h' : ↑q ∈ P) : p = q := by
  by_contra ne
  obtain ⟨a, b, c⟩ : IsCoprime (p : R) q := ((Nat.coprime_primes hp hq).2 ne).cast
  exact hP.one_notMem (c ▸ P.add_mem (P.mul_mem_left _ h) (P.mul_mem_left _ h'))

section
variable {k G : Type} [Field k] [Group G] {d : ℕ}

def ofMatrix (ρ : G →* Matrix (Fin d) (Fin d) k) : Representation k G (Fin d → k) :=
  (Matrix.toLinAlgEquiv' (R := k) (n := Fin d)).toAlgHom.toMonoidHom.comp ρ

theorem ofMatrix_apply (ρ : G →* Matrix (Fin d) (Fin d) k) (σ) : ofMatrix ρ σ = (ρ σ).toLin' := rfl

theorem ofMatrix_eq_one {ρ : G →* Matrix (Fin d) (Fin d) k} {σ} (h : ρ σ = 1) : ofMatrix ρ σ = 1 := by
  rw [ofMatrix_apply, h, Matrix.toLin'_one]; rfl

theorem isContinuous_ofMatrix [TopologicalSpace G] [TopologicalSpace k] [IsTopologicalRing k]
    {ρ : G →* Matrix (Fin d) (Fin d) k} (c : Continuous ρ) : IsContinuous (ofMatrix ρ) :=
  fun _ l => l.continuous_on_pi.comp (c.matrix_mulVec continuous_const)
end

variable {ℓ : ℕ} [Fact ℓ.Prime] {d w : ℕ}

structure IsExample (w : ℕ) (Q : ℕ → ℤ[X]) (ρ : AbsoluteGaloisGroupOfRationals →* Matrix (Fin d) (Fin d) ℚ_[ℓ]) : Prop where
  continuous : Continuous ρ
  unramified : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsInertia p σ → ρ σ = 1
  charpoly : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ → (ρ σ).charpoly = (Q p).map (Int.castRingHom _)
  monic (p) : (Q p).Monic
  degree (p) : (Q p).natDegree = d
  pure : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ z ∈ ((Q p).map (Int.castRingHom ℂ)).roots, ‖z‖ = (p : ℝ) ^ (w / 2 : ℝ)

end Weights.Examples
