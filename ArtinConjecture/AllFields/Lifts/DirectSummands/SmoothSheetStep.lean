import ArtinConjecture.AllFields.Lifts.LinkedCharacters.TorusStalkExtension
import ArtinConjecture.AllFields.Lifts.IwasawaQuotients.TangentVectors
import ArtinConjecture.AllFields.PatchedComplexes.Units.Basis
import ArtinConjecture.AllFields.Lifts.LinkedCharacters.DimensionBound
import ArtinConjecture.AllFields.Lifts.TamePrimeDefs
noncomputable section
namespace ArtinAllFields.GaloisLifts.DirectSummands
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev CyclicPatchedModules MovedPoints
open LinkedCharacters (red_le red_ge red_map red_sup red_ne)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}
  [IsCNL R] [IsCNL R'] [PComplete p R] [PComplete p R'] [PerfectField (ResidueField R)] [PerfectField (ResidueField R')] {y : (ℕ → Iwasawa O Γ) →+* R}
  {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} {val : (ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) → R} {𝔯 : Ideal R} {x : ArtinAllFields.Pt O Γ R}

theorem Sheet.map {δ : S.Tor (n + 1) →ₜ* Γ} (h : Sheet δ x 𝔯) (et : PEtale p x) {g : R →+* R'} (eg : PEtale p g) (ne : 𝔯.map g ≠ ⊤) : Sheet δ (x.map g) (𝔯.map g) := by
  have := FFinite.of_completeNoetherianLocal p R; have := FFinite.of_completeNoetherianLocal p R'; have := LinkedCharacters.isCohenMacaulay_of_pEtale et; have := LinkedCharacters.isCohenMacaulay_of_pEtale (x := x.map g) (eg.comp et)
  refine ⟨LocalRingTheory.cyc_map h.cyc (eg.flat (maximalIdeal_le_jacobson _ (PComplete.mem_maximalIdeal p R'))) ne, ?_⟩
  rw [← red_map]; exact LinkedCharacters.regular_map eg h.smooth (by rw [red_map]; exact red_ne ne)

end ArtinAllFields.GaloisLifts.DirectSummands
