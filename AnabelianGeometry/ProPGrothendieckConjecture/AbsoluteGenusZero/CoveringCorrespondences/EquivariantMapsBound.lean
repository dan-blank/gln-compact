import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountRootOfUnity

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function Polynomial

section
variable {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E]
  (C : Cy p G E) {M : Type} [AddCommGroup M] [Module ℚ_[p] M] (g : G → End ℚ_[p] M)

def equivariantMapSubmodule : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] E) where
  carrier := C.EquivariantMaps₂ g
  add_mem' := fun hx hy σ hσ => by rw [LinearMap.add_comp, LinearMap.comp_add, hx σ hσ, hy σ hσ]
  zero_mem' := fun σ _ => by simp
  smul_mem' := fun a x hx σ hσ => by rw [LinearMap.smul_comp, LinearMap.comp_smul, hx σ hσ]

theorem s1_bound [FiniteDimensional ℚ_[p] M] (hb : ∀ σ ∈ C.H, Bijective (g σ)) :
    FiniteDimensional ℚ_[p] (equivariantMapSubmodule C g) ∧ finrank ℚ_[p] (equivariantMapSubmodule C g) ≤ 2 * finrank ℚ_[p] M := by
  have h : Module.rank ℚ_[p] (equivariantMapSubmodule C g) < (2 * finrank ℚ_[p] M + 1 : ℕ) := by
    by_contra hn
    obtain ⟨v, hv⟩ := Module.le_rank_iff.1 (not_lt.1 hn)
    have := C.rb M g _ (fun i => (v i).1) (fun σ hσ => ⟨hb σ hσ, fun i => (v i).2 σ hσ⟩)
      (hv.map' (equivariantMapSubmodule C g).subtype (Submodule.ker_subtype _))
    omega
  have hf : FiniteDimensional ℚ_[p] (equivariantMapSubmodule C g) :=
    Module.rank_lt_aleph0_iff.1 (h.trans (Cardinal.natCast_lt_aleph0))
  refine ⟨hf, ?_⟩
  rw [← finrank_eq_rank] at h
  exact Nat.lt_succ_iff.1 (by exact_mod_cast h)

theorem s1_sep [FiniteDimensional ℚ_[p] M] (hF : C.AttainsHomBound g) (x : M) (hx : ∀ j ∈ C.EquivariantMaps₂ g, j x = 0) :
    x = 0 := by
  classical
  obtain ⟨hb, j, hj, hli⟩ := hF
  let M0 : Submodule ℚ_[p] M := ⨅ i, LinearMap.ker (j i)
  have hle : ∀ i, M0 ≤ LinearMap.ker (j i) := fun i => iInf_le _ i
  have hst : ∀ σ ∈ C.H, M0 ≤ M0.comap (g σ) := fun σ hσ y hy => by
    simp only [M0, Submodule.mem_comap, Submodule.mem_iInf, LinearMap.mem_ker] at hy ⊢
    intro i
    have := LinearMap.congr_fun (hj i σ hσ) y
    simpa [hy i] using this
  have := C.rb (M ⧸ M0) (fun σ => if h : σ ∈ C.H then M0.mapQ M0 (g σ) (hst σ h) else 0) _
    (fun i => M0.liftQ (j i) (hle i)) (fun σ hσ => by
      simp only [dif_pos hσ]
      have hs : Surjective (M0.mapQ M0 (g σ) (hst σ hσ)) := by
        intro y
        obtain ⟨y, rfl⟩ := M0.mkQ_surjective y
        obtain ⟨z, rfl⟩ := (hb σ hσ).2 y
        exact ⟨M0.mkQ z, rfl⟩
      refine ⟨⟨LinearMap.injective_iff_surjective.2 hs, hs⟩, fun i => ?_⟩
      ext y
      exact LinearMap.congr_fun (hj i σ hσ) y)
    (LinearIndependent.of_comp (LinearMap.lcomp ℚ_[p] E M0.mkQ) hli)
  have h2 := M0.finrank_quotient_add_finrank
  have h0 : M0 = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  rw [← Submodule.mem_bot ℚ_[p], ← h0]
  exact (Submodule.mem_iInf _).2 fun i => hx _ (hj i)

def twistedActionOnMaps (σ : G) : End ℚ_[p] (M →ₗ[ℚ_[p]] E) :=
  LinearMap.llcomp ℚ_[p] M E E (C.t σ⁻¹) ∘ₗ LinearMap.lcomp ℚ_[p] E (g σ)

theorem twistedActionOnMaps_apply (σ : G) (j : M →ₗ[ℚ_[p]] E) : twistedActionOnMaps C g σ j = C.t σ⁻¹ ∘ₗ j ∘ₗ g σ := rfl

theorem twistedActionOnMaps_mul (gm : ∀ σ ∈ C.I, ∀ σ' ∈ C.I, g (σ * σ') = g σ * g σ') {σ τ : G} (hσ : σ ∈ C.I)
    (hτ : τ ∈ C.I) (j : M →ₗ[ℚ_[p]] E) : twistedActionOnMaps C g (σ * τ) j = twistedActionOnMaps C g τ (twistedActionOnMaps C g σ j) := by
  simp only [twistedActionOnMaps_apply]
  rw [mul_inv_rev, C.mul.2 _ (inv_mem hτ) _ (inv_mem hσ), gm σ hσ τ hτ]
  rfl

theorem twistedActionOnMaps_one (g1 : g 1 = 1) (j : M →ₗ[ℚ_[p]] E) : twistedActionOnMaps C g 1 j = j := by
  rw [twistedActionOnMaps_apply, inv_one, C.mul.1, g1]; rfl

theorem s1_aeval (D : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] E)) (R : End ℚ_[p] D) (f : End ℚ_[p] M)
    (h : ∀ j, (R j).1 = j.1 ∘ₗ f) (c : ℚ_[p][X]) (j : D) : (aeval R c j).1 = j.1 ∘ₗ aeval f c := by
  have hp : ∀ n (j : D), ((R ^ n) j).1 = j.1 ∘ₗ f ^ n := by
    intro n
    induction n with
    | zero => intro j; rfl
    | succ n ih => intro j; rw [pow_succ, End.mul_apply, ih, h, pow_succ']; rfl
  induction c using Polynomial.induction_on' with
  | add a b h1 h2 => simp [h1, h2, LinearMap.comp_add]
  | monomial e a =>
    simp only [aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply, Submodule.coe_smul, hp,
      LinearMap.comp_smul]
end

end ProPGrothendieck.AbsoluteGenusZero.N
