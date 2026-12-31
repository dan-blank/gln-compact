import ArtinConjecture.AllFields.Lifts.LinkedCharacters.StalkRetractions
import ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.RankStep
import ArtinConjecture.AllFields.Lifts.DirectSummands.SheetDefs
import ArtinConjecture.AllFields.BaseChange.IntersectionLength.RegularIwasawaAlgebra
noncomputable section
namespace ArtinAllFields.GaloisLifts.LinkedCharacters
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev CyclicPatchedModules MovedPoints
open DirectSummands (red)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O} {x : ArtinAllFields.Pt O Γ R} {I J : Ideal R}

theorem red_le : red p x I ≤ J ↔ I ≤ J ∧ (p : R) ∈ J ∧ ∀ g, IsOfFinOrder g → LocalRingTheory.ch x g - 1 ∈ J := by
  rw [red, sup_le_iff, sup_le_iff, and_assoc, Ideal.span_singleton_le_iff_mem, tors, ArtinAllFields.Pt.map_augIdeal, Ideal.span_le, Set.image_subset_iff]; rfl

variable (x I) in
theorem red_ge : I ≤ red p x I ∧ (p : R) ∈ red p x I ∧ ∀ g, IsOfFinOrder g → LocalRingTheory.ch x g - 1 ∈ red p x I := red_le.1 le_rfl

theorem red_map (f : R →+* R') : (red p x I).map f = red p (x.map f) (I.map f) := by
  simp only [red, Ideal.map_sup, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]; try rfl

theorem red_sup : red p x (I ⊔ J) = red p x I ⊔ J := by rw [red, sup_right_comm I, sup_right_comm _ J, red]

variable [IsCNL R] [IsCNL R'] [PComplete p R] {y y' : (ℕ → Iwasawa O Γ) →+* R} {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} {δ : S.Tor (n + 1) →ₜ* Γ}

variable [FFinite p R]

theorem isCohenMacaulay_of_pEtale (et : PEtale p x) : IsCM R := et.isCohenMacaulay_of_pEtale_of_mem_jacobson (maximalIdeal_le_jacobson _ (PComplete.mem_maximalIdeal p R))

theorem red_ne (ne : I ≠ ⊤) : red p x I ≠ ⊤ := have hp := PComplete.mem_maximalIdeal p R
  ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (red_le.2 ⟨le_maximalIdeal ne, hp, fun _ => CyclicPatchedModules.Sd.tors_mem hp _⟩)

end ArtinAllFields.GaloisLifts.LinkedCharacters
