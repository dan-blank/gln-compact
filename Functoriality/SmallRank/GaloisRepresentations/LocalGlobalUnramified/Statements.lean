import Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Functoriality.SmallRank.GaloisRepresentations.WeightZeroFormsCM.Statements
import Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.DegreeShiftingStatements
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.FilteredComplement
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FrobeniusDegreeKernel
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.Subquotients
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.LocalTheorem
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.TraceCriterion
import Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} [NumberField F] [IsCMField F]
def AbR (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (ab : Pl F → kl l) : Prop :=
  ∀ w ∉ D.B, cP (E := F) w ≠ w → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → ab w = (ρb φ⁻¹).val.trace
structure Pc.IsUnramifiedTwistPiece {D : PGL2HeckeData F E} {E' : Cf l} (c : Pc D E') (ab : Pl F → kl l) (w₀ : Pl F) (X : Finset (Pl F)) : Prop where
  fin : Finite c.T.R
  alg : ∀ (o : OE E) (o' : OE E'), (o : Ql l) = o' → c.ev (algebraMap _ _ o) = algebraMap _ _ o'
  res : ∀ w ∉ D.B, cP (E := F) w ≠ w → Rsd c.T (c.ev (D.t w)) (ab w)
  dia : ∀ z, Rsd c.T (c.ev (D.s z)) (rs E (D.e z))
  val : ∀ a, ∃ o : OE E', (c.ψ.η a : c.T.R) = algebraMap _ _ o
  unr : ∀ w ∉ X, w ∉ UnitaryTraceFormula.ovP F l → c.ψ.Unr w
  ellU : ∃ cyc : RC F c.T.R, (∀ a, ∃ o : OE E', (cyc.η a : c.T.R) = algebraMap _ _ o) ∧
    (∀ w ∉ UnitaryTraceFormula.ovP F l, cyc.Unr w ∧ (cyc.loc w (D.ϖ w) : c.T.R) = qw w) ∧
    (∀ w ∈ UnitaryTraceFormula.ovP F l, ∀ f, Nat.card (𝓞 F ⧸ w.asIdeal) = l ^ f → ∀ n : ℕ, ¬ l ∣ n → (cyc.loc w (n : Fv w) : c.T.R) * (n : c.T.R) ^ f = 1) ∧
    ∀ w ∈ UnitaryTraceFormula.ovP F l, w ≠ w₀ → w ≠ cP (E := F) w₀ → ∃ k ≤ 2, ∀ y, Valued.v y = 1 → c.ψ.loc w y = cyc.loc w y ^ k
def DegreeShiftingUnramified₂ (ι : Ql l ≃+* ℂ) (D : PGL2HeckeData F E) (ab : Pl F → kl l) (𝔞 : Ideal D.T₀) (δ : ℕ) : Prop :=
  ∀ w₀ ∈ UnitaryTraceFormula.ovP F l, ∀ (Av : Finset (Pl F)) (E₁ : Cf l), E ≤ E₁ → FiniteDimensional ℚ_[l] E₁ →
    ∃ (E' : Cf l) (X : Finset (Pl F)) (I : Type) (_ : Finite I) (c : I → Pc D E'), E₁ ≤ E' ∧ FiniteDimensional ℚ_[l] E' ∧
      Disjoint X Av ∧ (∀ w ∈ X, cP (E := F) w ∈ X) ∧ (⨅ i, RingHom.ker (c i).ev) ^ δ ≤ 𝔞 ∧
      ∀ i, (c i).IsUnramifiedTwistPiece ab w₀ X ∧ ∀ θ R, Adm (c i) X θ R → IsLimitOfGL4CuspForms ι (c i) w₀ X θ R
variable {E' : Cf l} {D : PGL2HeckeData F E}
structure UnramifiedPieceHypotheses (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l)) (ab : Pl F → kl l) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) : Prop where
  abr : AbR D ρb ab
  ok : D.Ok
  w0 : w₀ ∈ UnitaryTraceFormula.ovP F l
  xc : ∀ w ∈ X, cP (E := F) w ∈ X
  res : Res F E ρb
  pc : c.IsUnramifiedTwistPiece ab w₀ X
  fd : FiniteDimensional ℚ_[l] E'
  le : E ≤ E'
  ζ : ∃ ζ : OE E', IsPrimitiveRoot ζ 53
  big : 60 < l
  lft : ∀ θ R, Adm c X θ R → IsLimitOfGL4CuspForms ι c w₀ X θ R
namespace T
def AdmExU : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (ab : Pl F → kl l) (c : Pc D E') (w₀ : Pl F) (X Z Av : Finset (Pl F)) (χ : ∀ w : Pl F, Fv w → (OE E')ˣ),
  UnramifiedPieceHypotheses ι ρb ab c w₀ X → Disjoint Z X → (∀ w ∈ Z, w ∉ UnitaryTraceFormula.ovP F l) → (∀ w ∈ Z, cP (E := F) w ≠ w) →
  (∀ w ∈ Z, ∃ n : ℕ, n.Prime ∧ n ≠ 2 ∧ n ≠ l ∧ (∀ y, χ w y ^ n = 1) ∧ (∀ y z, y ≠ 0 → z ≠ 0 → χ w (y * z) = χ w y * χ w z) ∧
    ∀ y, Valued.v (y - 1) < 1 → χ w y = 1) →
  ∃ θ R q, (∀ w ∈ Z, ∀ y, y ≠ 0 → θ.loc w y = χ w y) ∧ (∀ w ∈ R, w ∈ Av → w ∈ Z ∨ cP (E := F) w ∈ Z) ∧
    q ∈ R ∧ q ∉ Av ∧ ¬ θ.Unr q ∧ θ.Unr (cP (E := F) q) ∧ Adm c X θ R ∧ Adm c X θ.sq R
end T
end LocalGlobalTorsion
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion
def DegreeShiftingUniformUnramified : Prop := ∃ C₀ : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F], ∃ δ : ℕ, ∀ (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ) (E : Cf l) (q N m : ℕ) (Y Yu B : Finset (Pl F)) (c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N) ϖ
  (a : opI Yu B → OE E) (u : Pl F → OE E) (Z : DerivedPatching.PGL2IwahoriSystem (PolarisedDeformation.DiamondGroupRing E q N) Y c (opI Yu B) ϖ) (ab : Pl F → kl l),
  ModularityOverCMFields.IsAdmissibleCMField F → UnitaryTraceFormula.IsLargeCMField F 5 → ModularityOverCMFields.LargeUnramifiedSplitPrime C₀ l F → (heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B c ϖ u).Ok →
  (∀ w : opI Yu B, if w.1 ∈ Yu then a w = u w else rs E (a w) = ab w.1) →
  DegreeShiftingUnramified₂ ι (heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B c ϖ u) ab
    (primaryCohomologyAnnihilator Z (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E q N : _ →+* OE E) a) (PolarisedDeformation.DiamondGroupRing E q N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m)) δ
end LocalGlobalTorsion
end
end
