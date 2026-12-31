import Functoriality.Icosahedral.AdmissibleExactness
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.RealPlaceInduction
import Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Main
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.GaloisCharacters
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IcosahedralArtin.B
namespace InfinitesimalCharacterZero
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem pz_replicate_zero (N : ℕ) : pz (Multiset.replicate N (0 : ℤ × ℂ)) = Multiset.replicate N 0 := by
  simp [pz, Multiset.map_replicate]
theorem qz_replicate_zero (N : ℕ) : antiholomorphicExponents (Multiset.replicate N (0 : ℤ × ℂ)) = Multiset.replicate N 0 := by
  simp [antiholomorphicExponents, Multiset.map_replicate]
theorem r1 (n : ℕ) (s : Bool) : pz (restrictRealParameterToComplex (Multiset.replicate n ((.inl (s, 0) : SymmetricPowerDeduction.RI), (0 : ℝ)))) =
    Multiset.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.replicate_succ]
    unfold pz restrictRealParameterToComplex at ih ⊢
    rw [Multiset.cons_bind, Multiset.map_add, ih]
    simp
theorem rz (a b : ℕ) : pz (restrictRealParameterToComplex (Multiset.replicate a ((.inl (false, 0) : SymmetricPowerDeduction.RI), (0 : ℝ)) +
    Multiset.replicate b ((.inl (true, 0) : SymmetricPowerDeduction.RI), (0 : ℝ)))) = Multiset.replicate (a + b) 0 := by
  have e : ∀ s t, pz (restrictRealParameterToComplex (s + t)) = pz (restrictRealParameterToComplex s) + pz (restrictRealParameterToComplex t) := fun s t => by
    simp only [pz, restrictRealParameterToComplex, Multiset.add_bind, Multiset.map_add]
  rw [e, r1, r1, Multiset.replicate_add]
end InfinitesimalCharacterZero
end IcosahedralArtin.B
