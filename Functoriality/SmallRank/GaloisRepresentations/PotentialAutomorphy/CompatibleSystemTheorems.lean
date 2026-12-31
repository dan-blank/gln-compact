import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystems
import Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.LB
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n : ℕ}
def cyclotomicPowRep (l : ℕ) [Fact l.Prime] (a : ℤ) : Rep 1 (Ol l) := r1 fun g => A.integralCyclotomicCharacter₂ l g ^ a
theorem cyclotomicPowRep_val {l : ℕ} [Fact l.Prime] (a : ℤ) (g i j) : (gen (cyclotomicPowRep l a) g).val i j = eps l g ^ a := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← A.coe_integralCyclotomicCharacter, ← A.coe_integralUnit_inclusion, ← Units.val_zpow_eq_zpow_val,
    ← map_zpow, A.coe_integralUnit_inclusion]
  simp [cyclotomicPowRep, gen, TensorProductLifting.diagonalCharacters_val₂]
theorem cyclotomicPowRep_crystalline_deRham (Q : PadicHodgeFacts) {k : Fld} (fd : FiniteDimensional ℚ k) {l : ℕ} [Fact l.Prime] (a : ℤ) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    PadicHodge.cris 1 l k P (cyclotomicPowRep l a) ∧ PadicHodge.deRhamWithHodgeTateWeights 1 l k P (cyclotomicPowRep l a) fun _ => {-a} := by
  obtain ⟨χ, h1, c, d⟩ := PadicHodge.exists_cyc (PadicHodge.local_admissibility_laws l) (fun _ : Fin 1 => 0) (k := k) (P := P) ⟨fd, hP, hl⟩
  obtain rfl : χ = fun _ _ => 1 := funext fun i => funext fun g => Units.ext (Subtype.ext (by simpa using h1 i g))
  refine ⟨by simpa [cyclotomicPowRep] using A.cris_tw (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) c a, ?_⟩
  simpa using Q.deRhamRestrict 1 l k k P _ (cyclotomicPowRep l a) _ a le_rfl fd (A.isRep_rankOne_iff_isWeilCharacter.2 (A.isWeilCharacter_zpow A.isWeilCharacter_integralCyclotomicCharacter a))
    (PadicHodge.iso_of_eq fun g _ => Units.ext (by ext i j; rw [cyclotomicPowRep_val, cyclotomicTwist_val₃]; simp [gen, TensorProductLifting.diagonalCharacters_val₂, Subsingleton.elim i j])) d
theorem frob_res {k k' : Fld} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k'] (le : k ≤ k') {l : ℕ} [Fact l.Prime]
    {R : Rep n (Ql l)} (hR : IsHom (Gal k) R) {P : Ideal Zb} [P.IsMaximal] (u : Unram k P R) {φ}
    (hφ : IsFrob k' P φ) : ∃ ψ, IsFrob k P ψ ∧ R φ⁻¹ = R ψ⁻¹ ^ relativeResidueDegree₂ k k' P := by
  obtain ⟨ψ, hψ⟩ := ex_frob k P
  obtain ⟨f, -, hq⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ le P
  have h1 := frob_dec hψ (weilGroup_le_of_le le (mem_weilGroup_of_isFrob hφ))
  rw [deg_sub le hq (mem_weilGroup_of_isFrob hφ), deg_frob hφ, mul_one, zpow_natCast] at h1
  have := hR _ (pow_mem hψ.1 f) _ (mem_gal_of_mem_localInertiaGroup h1)
  rw [mul_inv_cancel_left, u _ h1, mul_one, hR.pow hψ.1] at this
  exact ⟨ψ, hψ, by rw [hR.inv (Gal_anti le hφ.1), hR.inv hψ.1, this, inv_pow, GaloisRepresentationBasics.relativeResidueDegree_eq_of_pow hq]⟩
end AutomorphicRepresentationsGL.LB
