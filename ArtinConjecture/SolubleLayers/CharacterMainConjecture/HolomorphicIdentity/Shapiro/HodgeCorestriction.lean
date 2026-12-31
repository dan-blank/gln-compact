import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Shapiro.MonomialRepresentations
import ArtinConjecture.SolubleLayers.PadicPeriods.ExponentialFunctoriality
import ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.Idempotent
import ArtinConjecture.SolubleLayers.PadicPeriods.Embeddings
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.Shapiro₂
open PadicHodge P P.Fn
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (Qp p) U] {H N : Subgroup (Γ p)}
  {ρ ρ' : Γ p → Module.End (Qp p) U} {c c' : Γ p → U} {f : ℕ} {b : Bool} {t : Γ p}

theorem dR_eq_tr (g) : deRhamTensorRep ρ g = tr g (ρ g) := rfl

theorem Acts.acts_deRham (A : Acts H ρ) : Acts (U := BdRScalarExtension p ⊗[Qp p] U) H (deRhamTensorRep ρ) := fun a x b y =>
  LinearMap.congr_fun (g := P.deRhamTensorRep ρ a ∘ₗ P.deRhamTensorRep ρ b) (TensorProduct.ext' fun e u => by simp only [LinearMap.comp_apply, dR_eq_tr, tr_tmul, tensorMap_galois_mul, A a x b y])

variable {χ : Γ p → (Qp p)ˣ} {π : U →ₗ[Qp p] Qp p} {v : U} (S : Summand H N ρ (fun g => χ g) π v)
include S

theorem Summand.period (h : HasBePeriod N (ofChar χ)) : HasBePeriod H ρ := by
  obtain ⟨x, m, n, e⟩ := h
  let j := LinearMap.toSpanSingleton (Qp p) U v
  obtain ⟨y, a, b, c⟩ := trace (U := BdRScalarExtension p ⊗[Qp p] U) (M := BdRScalarExtension p ⊗[Qp p] Qp p) S.fin S.acts.acts_deRham (tr 1 j x) fun g h => by
    rw [deRham_transport (ρ := ofChar χ) (g := g) (by simp) (by simp [j, S.incl g h, DeRhamPeriods₂.ofChar_apply, smul_smul, mul_comm]), e g h]
  refine ⟨y, b _ fun g _ => tr_mem (fun _ => galois_mem_bcrisFrobeniusInvariants _) _ (tr_mem (fun _ => galois_mem_bcrisFrobeniusInvariants _) _ m), ?_, a⟩
  rintro rfl
  obtain ⟨x, rfl⟩ := DeRhamPeriods₂.one.surjective x
  have := c (tr 1 π)
  simp only [DeRhamPeriods₂.one_apply, dR_eq_tr, tr_tmul, tensorMap_galois_one, show j 1 = v from one_smul _ _, S.one, LinearMap.map_zero] at this n
  exact n (this fun g a b => by rw [S.off g a b, TensorProduct.tmul_zero]).symm

end ArtinSoluble.C.Mix.HolomorphicIdentity.Shapiro₂
