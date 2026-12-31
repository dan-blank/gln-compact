import ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts.Main
import ArtinConjecture.AllFields.EveryField.OrdinaryHypotheses
import ArtinConjecture.AllFields.Assembly.Generic
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
open Gal
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {n : ℕ} {Λ : Type} [CommRing Λ] [ArtinSoluble.CA.IsCNL Λ] [Algebra ℤ_[p] Λ]

theorem Num.rich_and_mult_bot_eq_top_of_seed [FFinite p Λ] (ord : Ordinary) (f1 : F.F1) (dp : S.IsDeep) (large : S.Large) {P : GPt F n Λ} (h : IsRep S P) {e : Eig (n + 1) S Λ} (he : e.BelongsTo₂ P)
    {𝔰 𝔭 : Ideal Λ} (seed : IsSeedAt S P 𝔰) [𝔭.IsPrime] (le : 𝔭 ≤ 𝔰) (h0 : (p : Λ) ∉ 𝔭) (ht : ∀ j, P.t j ∉ 𝔭)
    (ind : ∀ j, ∃ 𝔯 : Ideal Λ, 𝔯.IsPrime ∧ 𝔭 ≤ 𝔯 ∧ 𝔯 ≤ 𝔰 ∧ ∀ i, P.t i ∈ 𝔯 ↔ i ≠ j) :
    D.MultiplicityLowerBound e 𝔭 ∧ ∀ V k, D.mult ⊥ V e 𝔭 k = D.mult ⊤ V e 𝔭 k := by
  obtain ⟨W, _, _, _, ⟨𝒪⟩⟩ := ord.ex p E F.odd
  exact ChartCharacters.rich_and_mult_bot_eq_mult_top D 𝒪 f1 dp large h he seed le h0 ind

end ArtinAllFields.EF.Sh
