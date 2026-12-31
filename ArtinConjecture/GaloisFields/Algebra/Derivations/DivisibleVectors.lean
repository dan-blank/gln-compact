import ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionDefs
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.GaloisFields.Algebra.Derivations.EtaleExtension
set_option autoImplicit false
set_option linter.style.haveILetI false
open IsLocalRing Filter

noncomputable section
namespace ArtinGaloisProofs.DerivationAdicApproximation

theorem der_pow_mem {T K : Type} [CommRing T] [CommRing K] (eT : T →+* K) (heT : Function.Injective eT) (c : K)
    (D : Derivation ℤ K K) (δ : T → T) (hδ : ∀ a, eT (δ a) = c * D (eT a)) (M : Ideal T) :
    ∀ l : ℕ, ∀ x ∈ M ^ (l + 1), δ x ∈ M ^ l := by
  have hadd : ∀ x y, δ (x + y) = δ x + δ y := fun x y => heT (by simp [hδ, mul_add])
  have hmul : ∀ x y, δ (x * y) = x * δ y + y * δ x := fun x y => heT (by
    simp only [map_add, map_mul, hδ, Derivation.leibniz, smul_eq_mul]; ring)
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    intro x hx
    rw [Submodule.pow_succ] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [hmul]
      refine add_mem (Ideal.mul_mem_right _ _ ha) ?_
      rw [Submodule.pow_succ, mul_comm b]
      exact Ideal.mul_mem_mul (ih a ha) hb
    | add a _ b _ ha hb => rw [hadd]; exact add_mem ha hb

theorem mem_of_close {T ι : Type} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] [Fintype ι]
    (M : Submodule T (ι → T)) (v : ι → T)
    (h : ∀ l : ℕ, ∃ w ∈ M, ∀ i, v i - w i ∈ maximalIdeal T ^ l) : v ∈ M := by
  classical
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mem_bot T,
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := (ι → T) ⧸ M) (maximalIdeal T) (maximalIdeal.isMaximal T).ne_top,
    Submodule.mem_iInf]
  intro l
  obtain ⟨w, hw, hwl⟩ := h l
  have : Submodule.Quotient.mk v = M.mkQ (∑ i, (v i - w i) • Pi.single i (1 : T)) := by
    rw [show (∑ i, (v i - w i) • Pi.single i (1 : T)) = v - w from (pi_eq_sum_univ' (v - w)).symm, Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    simpa using hw
  rw [this, map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]; exact Submodule.smul_mem_smul (hwl i) Submodule.mem_top

theorem det_sub_mem {T : Type} [CommRing T] (I : Ideal T) {N : ℕ} (A B : Matrix (Fin N) (Fin N) T)
    (h : ∀ r c, A r c - B r c ∈ I) : A.det - B.det ∈ I := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext r c
  exact Ideal.Quotient.eq.2 (h r c)

def divSub {T R K ι : Type} [CommRing T] [CommRing R] [CommRing K] [Fintype ι] (u : T →+* R) (e : R →+* K)
    (q c : K) (α : ι → K) : Submodule T (ι → T) where
  carrier := {v | ∃ z, c * ∑ l, α l * e (u (v l)) = q * e z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro v w ⟨z, hz⟩ ⟨z', hz'⟩
    refine ⟨z + z', ?_⟩
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, hz, hz']
  smul_mem' := by
    rintro t v ⟨z, hz⟩
    refine ⟨u t * z, ?_⟩
    rw [map_mul, mul_left_comm, ← hz, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring

end ArtinGaloisProofs.DerivationAdicApproximation
