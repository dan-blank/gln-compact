import ArtinConjecture.GaloisFields.Statements.HidaFamilies.AlgebraicLemmas
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BlockPolynomialIdentity
open ArtinGalois.BlockPermutationLemmas

variable {B : Type} [CommRing B] {N : ℕ}

theorem phi_eq_zero (m : ℕ) (σ : Equiv.Perm (Fin N)) (h : σ ∉ BlockPermutationGroup N m) :
    MvPolynomial.rename (Sum.elim id σ) (Phi (B := B) (N := N) m) = 0 := by
  have h' : ¬ ∀ a, ((σ a : ℕ) < m) ↔ ((a : ℕ) < m) := h
  obtain ⟨a', ha⟩ := not_forall.mp h'
  unfold Phi
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (σ a')) ?_
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ a') ?_
  have hne : ((σ a' : ℕ) < m) ≠ ((a' : ℕ) < m) := fun e => ha (Iff.of_eq e)
  rw [if_pos hne]
  simp

theorem rename_decomp (m : ℕ) {ι : Type} [Fintype ι] (f g : ι → MvPolynomial (Fin N) B)
    (hd : (∑ j, MvPolynomial.rename Sum.inl (f j) * MvPolynomial.rename Sum.inr (g j))
      = Phi (B := B) (N := N) m) (σ : Fin N → Fin N) :
    MvPolynomial.rename (Sum.elim id σ) (Phi (B := B) (N := N) m)
      = ∑ j, f j * MvPolynomial.rename σ (g j) := by
  rw [← hd, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, MvPolynomial.rename_rename, MvPolynomial.rename_rename,
    Sum.elim_comp_inl, Sum.elim_comp_inr, MvPolynomial.rename_id_apply]

end ArtinGaloisProofs.BlockPolynomialIdentity
