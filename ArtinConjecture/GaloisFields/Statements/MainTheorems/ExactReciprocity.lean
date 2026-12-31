import Mathlib
import Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import ArtinConjecture.GaloisFields.Statements.MainTheorems.StrongArtinDedekind
set_option autoImplicit false
open NumberField
open scoped Pointwise
noncomputable section
namespace ArtinGalois.TopX
open DworkFamily.St
abbrev M : AutomorphicRepresentation.Match := fun rec _ _ _ _ => AutomorphicRepresentation.Rep.Rec rec
section E
variable (rec : LocalCorrespondence.Rec)
def InductionOfAllowedRank (P : ℕ → Prop) (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] : Prop :=
  ∀ n (π : AutomorphicRepresentation.Rep K n) x, P n → π.Cuspidal → π.HasCentralExponent₃ x →
    ∃ (φ : AutomorphicRepresentation.Fam K n) (ψ : AutomorphicRepresentation.Fam F (n * Module.finrank F K)), π.Rec rec φ ∧ φ.Ind ψ ∧ AutomorphicRepresentation.Automorphic rec M ψ {x}
def BaseChangeOfCuspidalOfRank (P : ℕ → Prop) (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] : Prop :=
  ∀ n (π : AutomorphicRepresentation.Rep F n) x, P n → π.Cuspidal → π.HasCentralExponent₃ x →
    ∃ (φ : AutomorphicRepresentation.Fam F n) (ψ : AutomorphicRepresentation.Fam K n), π.Rec rec φ ∧ φ.Res ψ ∧ AutomorphicRepresentation.Automorphic rec M ψ {x}
end E
def MainTheoremsAbstractFields : Prop := LocalCorrespondence.LLC ∧ ArtinGalois.Top.ArtinAll ∧ ArtinGalois.Top.DedekindAll ∧
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → AutomorphicRepresentation.WellDefined rec ∧
    (∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], AutomorphicRepresentation.StrongArtin F rec (fun _ _ => True)) ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois ℚ F] [IsGalois ℚ K],
      AutomorphicRepresentation.Induction F rec (AutomorphicRepresentation.Automorphic rec M) K ∧ AutomorphicRepresentation.BaseChange F rec (AutomorphicRepresentation.Automorphic rec M) K
end ArtinGalois.TopX
