import ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.RankStep
noncomputable section
namespace ArtinAllFields.GaloisLifts.LinkedCharacters
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev CyclicPatchedModules MovedPoints
open scoped PolarWords LocalRingTheory
open Ideal (span span_insert span_singleton_le_iff_mem)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O} {𝔯 : Ideal R}

variable [IsCNL R] [IsCNL R'] [PComplete p R]

variable (𝔯) in
structure RegularDerivativeZeroCondition (ν : Iwasawa R S.LevelClassGroup) : Prop where
  reg : Reg (𝔯 ⊔ span {(p : R)}) (S.int ν 1)
  un : ∃ a ∈ S.U, IsUnit (S.der ν (S.kummerClass a))
  ne : S.int ν F.dε ∉ 𝔯 ⊔ span {(p : R), S.int ν 1}
  mem : S.int ν F.dε ∈ maximalIdeal R

variable [FFinite p R] [FFinite p R'] {e : ℕ → Bool} {y : (ℕ → Iwasawa O Γ) →+* R} {B : Ideal R} {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} {ν : Iwasawa R S.LevelClassGroup}
  {val : (ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) → R} {δ : S.Tor (n + 2) →ₜ* Γ} {y₀ : Pt O (S.Tor (n + 1)) R'} {ι : R' →+* R} {𝔞₀ : Ideal R'}
  (d : RegularDerivativeZeroCondition 𝔯 ν) (o : IsOverStalk δ (base y) y₀ ι) (cyc : IsCyc S y₀ 𝔞₀) (h𝔯 : 𝔯 = 𝔞₀.map ι ⊔ LocalRingTheory.AugmentationIdeal₃ (LocalRingTheory.onU δ (base y)))
include o cyc h𝔯

include d

end ArtinAllFields.GaloisLifts.LinkedCharacters
