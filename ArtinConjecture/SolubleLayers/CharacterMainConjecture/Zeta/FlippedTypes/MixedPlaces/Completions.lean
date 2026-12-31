import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.MixedPlaces.FlippedDatum
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.MixedPlaces.TestFactorisation
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.KroneckerCycle
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.HaarCosetSums
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.Exponentials
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.Main
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.LogarithmZeros
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TowerExistence
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TateModules
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Conjugation
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.FieldPlace
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.ProductDisc
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Cauchy
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Local
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Dense
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.Exponentials
namespace ArtinSoluble.C.Zeta.Flip.MixedPlaces
open Z PadicHodge NumberField Rec ThetaClass
open Z.K (CMTypeData Induces FlipDat)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {star : Bool} {k F : IntermediateField ℚ Qb} [NumberField k] [NumberField F]

variable (B F) in
structure Loc (g : GQ) where
  K : IntermediateField ℚ_[p] (PadicAlgCl p)
  [fin : FiniteDimensional ℚ_[p] K]
  j : F →+* K
  cx : Emb p K → F →+* ℂ
  field : ∀ s, s ∈ K.fixingSubgroup ↔ B.loc g s ∈ grp F
  coe : ∀ x, (j x : PadicAlgCl p) = B.emb g x
  compl : TateFactorsClassNumber.Lat.IsCompl p (pl F (B.inducedPlace g)) j
  hcx : ∀ τ x, B.ι (cx τ x) = τ (j x)
  emb : ∀ s, cx (Rec.emb K s) = Zeta.emb F (g * B.loc g s)

attribute [instance] Loc.fin

variable {ι : Type} [Fintype ι] {g : ι → GQ} (C : ∀ i, Loc B F (g i))

variable (t star) in
structure EmbeddingPlaces₂ extends Places B.ι (fun i => (C i).j) (fun i => (C i).cx) (Zeta.pl F '' B.P star) (Zeta.pl F '' t.mixed) where
  placeEmbedding : ∀ a, pl (Zeta.emb F a) = Zeta.pl F (B.inducedPlace a)
  v_eq : ∀ i, v i = Zeta.pl F (B.inducedPlace (g i))
  memP : ∀ v, Zeta.pl F v ∈ Zeta.pl F '' B.P star ↔ v ∈ B.P star
  memM : ∀ v, Zeta.pl F v ∈ Zeta.pl F '' t.mixed ↔ v ∈ t.mixed

variable {X : CMTypeData k p} {D : P.Boundary p ℂ_[p]} {f : ℕ} {T : FlipDat X D f} (d : Dat t star T)

variable [Algebra k F] [IsScalarTower k F Qb]

variable (cs : K.FlipCst k p ℂ_[p] f)
include d cs

variable {C} (S : EmbeddingPlaces₂ t star C)

end ArtinSoluble.C.Zeta.Flip.MixedPlaces
