import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime]
theorem isRep_cyclotomicTwist {H : Subgroup G} {R : Rep n (Ql l)} (hR : IsRepQ H R) (a : ℤ) : IsRepQ H (twE R a) :=
  ⟨fun x hx y hy => Units.ext (by
    rw [Units.val_mul, cyclotomicTwist_val₃, cyclotomicTwist_val₃, cyclotomicTwist_val₃, hR.1 x hx y hy, GaloisComparison.eps_mul, mul_zpow, smul_mul_smul_comm,
      Units.val_mul]), by
    simp only [cyclotomicTwist_val₃]
    exact (((GaloisComparison.eps_cont l).zpow₀ a fun g => .inl (eps_ne g)).continuousOn).smul hR.2⟩
variable (X : SolubleAutomorphy)
include X
omit X in
theorem semisimple_of_scalar_multiple {H : Subgroup G} {R R' : Rep n (Ql l)} (e : ∀ g ∈ H, ∃ c : Ql l, c ≠ 0 ∧ (R' g).val = c • (R g).val)
    (h : IsSemisimpleOn₂ H R) : IsSemisimpleOn₂ H R' := by
  have st : ∀ V : Submodule (Ql l) (Fin n → Ql l), (∀ g ∈ H, ∀ v ∈ V, (R' g).val *ᵥ v ∈ V) ↔
      ∀ g ∈ H, ∀ v ∈ V, (R g).val *ᵥ v ∈ V := fun V => forall₂_congr fun g hg => forall₂_congr fun v _ => by
    obtain ⟨c, c0, e⟩ := e g hg
    rw [e, Matrix.smul_mulVec, V.smul_mem_iff c0]
  intro V hV
  obtain ⟨V', a, b⟩ := h V ((st V).1 hV)
  exact ⟨V', (st V').2 a, b⟩
end AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime]
theorem pick {H E : Type} [Group H] [Field E] [CharZero E] {d : ℕ} {ρ ρ' : Fin d → H →* Mat n E}
    (h : ∀ i, Irred (ρ i)) (h' : ∀ i, GaloisRepresentationBasics.IsSemisimpleMatrixRep (ρ' i)) (e : ∀ g, ∑ i, trc (ρ i) g = ∑ i, trc (ρ' i) g) (i) :
    ∃ j, trc (ρ i) = trc (ρ' j) := by
  choose I fI m s r a c1 c2 c3 _ c5 using fun j => GaloisRepresentationBasics.IsSemisimpleMatrixRep.dc n _ (h' j)
  have tr : ∀ j g, trc (ρ' j) g = ∑ x, trc (s j x) g := fun j g => by
    rw [trc, ← mul_one (ρ' j g), ← c5 j, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc, c2, Matrix.trace_mul_cycle, c3, Matrix.one_mul, trc]
  have := multiset_eq_of_sum_irreducible_eq (M := Finset.univ.val.map fun i => trc (ρ i))
    (M' := Finset.univ.val.map fun x : Σ j, I j => trc (s x.1 x.2)) (by simpa using fun j => ⟨_, _, h j, rfl⟩)
    (fun _ h => by obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 h; exact ⟨_, _, c1 x.1 x.2, rfl⟩) (by
      funext g
      rw [← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum, Finset.sum_apply, Finset.sum_apply, e,
        Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun j _ => tr j g)
  obtain ⟨⟨j, x⟩, -, hx⟩ := Multiset.mem_map.1 (this ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  refine ⟨j, hx.symm.trans (funext fun g => ?_)⟩
  have hm : m j x = n := by simpa [trc] using congrFun hx 1
  have := c2 j x g
  have h3 := c3 j x
  rw [trc, trc, ← mul_one (ρ' j g), ← (Matrix.mul_eq_one_comm_of_equiv (finCongr hm)).1 h3, ← Matrix.mul_assoc, this,
    Matrix.trace_mul_cycle, h3, Matrix.one_mul]
theorem unitary_of_RACSDC {K : Type} [Field K] [NumberField K] [IsCMField K] {π : Cusp K (Fin n)} (h : π.IsRegularAlgebraicConjSelfDual) : π.Unitary := by
  obtain ⟨s, hs⟩ := π.2.1
  have h1 : Cen (π.cj (cc0 K)).1 s := fun φ hφ t g => by
    rw [ArthurClozelStrongLifting.cusp_conj_val] at hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    simp [LinearMap.funLeft_apply, adelicTransport_mul, adelicTransport_adelicScalar, ideleTransport_archIdele, hs ψ hψ]
  have := π.dual.cen_unique (h.2 ▸ h1) (π.cen_dual hs)
  exact ⟨s, by have := congrArg Complex.re this; simp at this; linarith, hs⟩
variable (X : SolubleAutomorphy)
include X
end AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
end
end
