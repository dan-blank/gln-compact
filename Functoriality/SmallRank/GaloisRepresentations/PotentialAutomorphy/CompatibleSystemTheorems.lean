import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystems
import Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped Pointwise Classical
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
end AutomorphicRepresentationsGL.LB
