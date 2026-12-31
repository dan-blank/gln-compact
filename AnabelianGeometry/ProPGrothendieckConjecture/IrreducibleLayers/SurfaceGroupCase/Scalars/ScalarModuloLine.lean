import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Trace

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {R S : Type} [CommRing R] [CommRing S] {h : ℕ}
def symplecticDualVector (ξ : Fin h ⊕ Fin h → R) : Fin h ⊕ Fin h → R := Sum.elim (fun i => -ξ (.inr i)) fun i => ξ (.inl i)
theorem s1_dot (ξ w : Fin h ⊕ Fin h → R) : mu ξ w = symplecticDualVector ξ ⬝ᵥ w := by
  simp only [mu, dotProduct, Fintype.sum_sum_type, symplecticDualVector, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem s1_map (φ : R →+* S) (ξ : Fin h ⊕ Fin h → R) : symplecticDualVector (φ ∘ ξ) = φ ∘ symplecticDualVector ξ := funext (by rintro (i | i) <;> simp [symplecticDualVector])
theorem s1_mu (φ : R →+* S) {ξ : Fin h ⊕ Fin h → R} {J m} (e : ∀ w, mu ξ (J *ᵥ w) = m * mu ξ w) (w) : mu (φ ∘ ξ) (J.map φ *ᵥ w) = φ m * mu (φ ∘ ξ) w := by
  have : symplecticDualVector ξ ᵥ* J = m • symplecticDualVector ξ := funext fun i => by simpa [s1_dot, dotProduct_mulVec, -mulVec_single] using e (Pi.single i 1)
  rw [s1_dot, s1_dot, dotProduct_mulVec, s1_map, ← smul_eq_mul, ← smul_dotProduct]
  congr 1
  funext i
  rw [← RingHom.map_vecMul, this]
  simp
end ProPGrothendieck.IR
