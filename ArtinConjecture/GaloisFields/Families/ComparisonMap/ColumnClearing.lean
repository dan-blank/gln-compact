import ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ExplicitComparisonMap
import ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.DiagonalCommutation
import ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RestrictToPlaces
import ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import ArtinConjecture.GaloisFields.Families.LevelSubgroups.LocalElements
set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped Classical
open Matrix
noncomputable section
namespace ArtinGaloisProofs.ColumnClearing
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B}

lemma mem_levelSubgroup₄ {n cc : ℕ} {g : FiniteAdelicGL₁₁ D} : g ∈ LevelSubgroup D n cc ↔ g ∈ LevelSubgroupConditions D n cc :=
  Set.ext_iff.1 (ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc).1 g

variable {c : Coef B} {n cc : ℕ} {w : RamanujanSelberg.Pl D.K}

lemma not_S0 (hP : D.LiesAbovePlaceSet₂ D.P w) : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w := by
  rintro ⟨v, ⟨-, hv⟩, h⟩
  obtain ⟨v', hv', h'⟩ := hP
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D h' h] at hv'
  exact hv hv'

lemma not_Rn (hP : D.LiesAbovePlaceSet₂ D.P w) : ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w := by
  rintro ⟨v, hv, h⟩
  obtain ⟨v', hv', h'⟩ := hP
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D h' h] at hv'
  unfold Datum.AuxiliaryPlaceSet₂ at hv
  split at hv
  · exact hv.elim
  · obtain ⟨i, rfl⟩ := hv
    exact D.qS i n (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv')

lemma inLocalLevelSubgroup_iff (hP : D.LiesAbovePlaceSet₂ D.P w) (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    InLocalLevelSubgroup D n cc w g ↔ g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc :=
  ⟨fun h => h.2.1 hP, fun h => ⟨fun h' => (not_S0 hP h').elim, fun _ => h, fun h' => (not_Rn hP h').elim,
    fun h' => (h' (ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun _ hv => Or.inl (Or.inr hv)) hP)).elim⟩⟩

lemma mem_levelSubgroup_loc (hP : D.LiesAbovePlaceSet₂ D.P w) {s s' : FiniteAdelicGL₁₁ D} (hs : s ∈ LevelSubgroup D n cc)
    (hoff : ∀ w', w' ≠ w → atW D w' s' = atW D w' s) (hw : atW D w s' ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) :
    s' ∈ LevelSubgroup D n cc := by
  rw [mem_levelSubgroup₄] at hs ⊢
  intro w'
  by_cases h : w' = w
  · subst h; exact (inLocalLevelSubgroup_iff hP _).2 hw
  · rw [hoff w' h]; exact hs w'

variable {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {U' : Subgroup (FiniteAdelicGL₁₁ D)}
  {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}

end ArtinGaloisProofs.ColumnClearing
