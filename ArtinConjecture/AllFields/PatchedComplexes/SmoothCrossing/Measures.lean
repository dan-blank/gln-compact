import ArtinConjecture.AllFields.PatchedComplexes.SuccessiveStalks.MeasurePair
namespace ArtinAllFields.CyclicPatchedModules.SmoothCrossing
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
  {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {e : ℕ → Bool} (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) {l : Fin (n + 1)} {ν : Iwasawa a.R S.LevelClassGroup}
include H

theorem subsequentRankMeasure_of_update (lt : j < l) {b} (h : a.IsNextZetaMeasure (Function.update e (j + 1) b) l ν) : a.IsNextZetaMeasure e l ν := SuccessiveStalks.subsequentRankMeasure_of_update_of_lt a H lt h

theorem first_moments {μ : Iwasawa σ.B S.LevelClassGroup} {u : (Iwasawa σ.B S.LevelClassGroup)ˣ}
    (h : μ - u * specialPointMeasure σ ∈ (Th.sheet (σ.δ.pull (head S (j + 1) _)) ⊔ (tors O _).map σ.δ).map (algebraMap σ.B _) ⊔ tors σ.B S.LevelClassGroup) :
    ∃ x y : σ.Λˣ, σ.π (S.int μ 1) = x * σ.eis.L ∧ σ.eis.L ∣ σ.π (S.int μ F.dε) - y * σ.eis.L' ∧
      ∀ b : S.U₀, σ.π (S.der μ (S.kummerClass b)) - x * σ.eis.dL b ∈ Ideal.span {(p : σ.Λ), σ.eis.L} := SuccessiveStalks.first_moments h

end ArtinAllFields.CyclicPatchedModules.SmoothCrossing
