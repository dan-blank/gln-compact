import ArtinConjecture.GaloisFields.Statements.CohomologyComparison.UniformLevel
import ArtinConjecture.GaloisFields.Families.LevelChange.LevelLoweringReduction
import ArtinConjecture.GaloisFields.Families.LevelChange.LevelInclusion
import ArtinConjecture.GaloisFields.Families.OrdinaryComparison.CochainNaturality
import ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.QuotientCoefficients
import ArtinConjecture.GaloisFields.Families.OrdinaryOperators.DistinctPlacesCommute
import ArtinConjecture.GaloisFields.Families.ModelComparison.OpenIdealMatching
import ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RamifiedPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MatchesRestrictScalars
open ArtinGalois.Fam ArtinGalois.Fam.UniformLevelHeckeOperators
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

abbrev OpFam (W0 : BasicWeightData D) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) : Type := AllOperatorIndex D c W0 n → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc)

abbrev IsOperatorFamily (W0 : BasicWeightData D) (πU : ∀ w : PPl D, w.1.adicCompletion D.K) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
    (op : OpFam W0 𝔞 cc) : Prop :=
  ∀ x, IsIndexedOperatorOverRing W0 (Ideal.Quotient.mk 𝔞) cc πU x (op x)

def tC {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) :
    HeckeOperatorIndex₆ D c W0 n → ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)
  | Sum.inl a => C.opT n (T D c n a.1 (a.2.val + 1))
  | Sum.inr h => C.opH n h

theorem isChain_tC {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) : ∀ t, IsChain (C.d n) (tC C (n := n) t)
  | Sum.inl a => C.opT_isChain n (T D c n a.1 (a.2.val + 1))
  | Sum.inr h => C.opHc n h

def MatchesHeckeOperators (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (πU : ∀ w : PPl D, w.1.adicCompletion D.K)
    (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) : Prop :=
  ∃ op : OpFam W0 𝔞 cc, IsOperatorFamily W0 πU 𝔞 cc op ∧
    Matches (C.base n (Ideal.Quotient.mk 𝔞)) (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) (InvertibleOperatorIndex₃ D n) (NilpotentOperatorIndex₃ D n)
      (fun j => cochainMapOfHom D (op (invertibleOperatorSelect W0 j)))
      (nComb W0 (R := LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (𝟙 (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))) fun x => cochainMapOfHom D (op x))
      (HeckeOperatorIndex₆ D c W0 n) (fun w => C.opA n 𝔞 (tC C w) (isChain_tC C w)) (fun t => cochainMapOfHom D (op (Sum.inr t)))

def pOf {W0 : BasicWeightData D} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ} (op : OpFam W0 𝔞 cc) (w : RPl D n) (i : ℕ) :
    CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc :=
  if h : i < B.b + 2 then op (Sum.inl (Sum.inr (Sum.inl (w, ⟨i, h⟩)))) else 0

def mOf {W0 : BasicWeightData D} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ} (op : OpFam W0 𝔞 cc) (w : RPl D n) (i : ℕ) :
    CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc :=
  if h : i < B.b + 1 then op (Sum.inl (Sum.inr (Sum.inr (w, ⟨i, h⟩)))) else 0

variable {W0 : BasicWeightData D} {πU : ∀ w : PPl D, w.1.adicCompletion D.K} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)}

theorem hasOperatorPropertiesAt_of_operators {cc : ℕ} {op : OpFam W0 𝔞 cc} (h : IsOperatorFamily W0 πU 𝔞 cc op) :
    HasOperatorPropertiesAt W0 πU 𝔞 cc (fun w i => op (Sum.inr (Sum.inl (w, i)))) (fun w => op (Sum.inl (Sum.inl w))) (pOf op)
      (mOf op) := by
  refine ⟨fun w i => h (Sum.inr (Sum.inl (w, i))), fun w => h (Sum.inl (Sum.inl w)), fun w i hi => ?_, fun w i hi => ?_⟩
  · rw [pOf, dif_pos (by omega : i < B.b + 2)]; exact h (Sum.inl (Sum.inr (Sum.inl (w, ⟨i, by omega⟩))))
  · rw [mOf, dif_pos (by omega : i < B.b + 1)]; exact h (Sum.inl (Sum.inr (Sum.inr (w, ⟨i, by omega⟩))))

theorem pOf_val {cc : ℕ} (op : OpFam W0 𝔞 cc) (w : RPl D n) (i : Fin (B.b + 2)) :
    pOf op w i.val = op (Sum.inl (Sum.inr (Sum.inl (w, i)))) := dif_pos i.isLt

theorem mOf_val {cc : ℕ} (op : OpFam W0 𝔞 cc) (w : RPl D n) (i : Fin (B.b + 1)) :
    mOf op w i.val = op (Sum.inl (Sum.inr (Sum.inr (w, i)))) := dif_pos i.isLt

theorem ops_exist (hπ : ∀ w, IsUnif (D := D) (πU w)) {cc : ℕ} (h1 : OpHyp D c W0 n 𝔞 cc) :
    ∃ op : OpFam W0 𝔞 cc, IsOperatorFamily W0 πU 𝔞 cc op := by
  refine ⟨fun x => Classical.epsilon (IsIndexedOperatorOverRing W0 (Ideal.Quotient.mk 𝔞) cc πU x), fun x => Classical.epsilon_spec ?_⟩
  rcases x with (w | ⟨w, i⟩ | ⟨w, i⟩) | ⟨w, i⟩ | hh
  · exact upOperatorsExistAllBases_holds B D c W0 n 𝔞 cc h1 w.1 w.2 (πU w) (hπ w)
  · exact (positiveOperatorsExistAllBases_holds B D c W0 n 𝔞 cc h1 w.1 w.2).1 i.val (by omega)
  · exact (positiveOperatorsExistAllBases_holds B D c W0 n 𝔞 cc h1 w.1 w.2).2.1 i.val (by omega)
  · exact (sphericalHeckeOperatorsExistAllBases_holds B D c W0 n 𝔞 cc h1 w.1 w.2).1 (i.val + 1) (by omega) (by omega)
  · exact heckeAlgebraOperatorsExistAllBases_holds B D c W0 n 𝔞 cc h1 hh

theorem top (hops : OpsIn2) (hG : GalStabIn) (hOF : OpenFin) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0))
    (hSp : C.Spec2 W0) :
    ∃ πU : ∀ w : PPl D, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 → ∃ K : ℕ, ∀ cc, K ≤ cc → MatchesHeckeOperators W0 C πU 𝔞 cc := by
  obtain ⟨πU, hπ, hs⟩ := hSp
  refine ⟨πU, hπ, fun n 𝔞 ha => ?_⟩
  obtain ⟨hid, -⟩ := hOF B D c n 𝔞 ha
  obtain ⟨-, -, h7, h8T, h8U, h8H, h8R, h8G, -⟩ := hops
  obtain ⟨c7, hc7⟩ := h7 B D c W0 n 𝔞 hid
  obtain ⟨c8, hc8⟩ := h8G B D c W0 n 𝔞 hid
  obtain ⟨c0, hc0⟩ := hs n 𝔞 ha
  refine ⟨1 + c8 + c7 + c0, fun cc hK => ?_⟩
  have hop : OpHyp D c W0 n 𝔞 cc := ⟨hid, by omega, hc7 cc (by omega)⟩
  obtain ⟨op, hok⟩ := ops_exist (πU := πU) hπ hop
  choose ψI hψI using fun w : PlaceOutsideLevel D n => (h8T B D c W0 n 𝔞 cc hop w.1 w.2).2
  have eG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹), ∃ ψ, ∀ hγ : GalK D γ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' ψ := fun γ hγ' =>
    if h : GalK D γ then (hc8 cc (by omega) hop γ h hγ' (hG B D n cc γ h (by omega))).imp fun ψ hψ _ => hψ
    else ⟨0, fun h' => absurd h' h⟩
  choose ψG hψG using eG
  obtain ⟨hT, hU, hP, hM⟩ := hasOperatorPropertiesAt_of_operators hok
  obtain ⟨f, hf, hfω⟩ := hc0 cc (by omega) _ ψI (fun hh => op (Sum.inr (Sum.inr hh))) _ _ _ ψG hT hψI
    (fun hh => hok (Sum.inr (Sum.inr hh))) hU hP hM fun γ hγ hγ' => hψG γ hγ' hγ
  refine ⟨op, hok, f, fun i => ⟨(hf i).1, (hf i).2.trans ?_⟩, ?_⟩
  · congr 1
    · funext j
      rcases j with w | w
      · rfl
      · exact congrArg (cochainMapOfHom D) (pOf_val op w (Fin.last (B.b + 1)))
    · funext j
      rcases j with ⟨w, i⟩ | ⟨w, i⟩
      · simp only [nComb, nCoef, nCst, firstOperatorSelect, pOf_val]
      · simp only [nComb, nCoef, nCst, firstOperatorSelect, invertibleOperatorSelect, mOf_val]
        rw [← pOf_val op w (Fin.last (B.b + 1))]; rfl
  · rintro (⟨w, i⟩ | hh)
    · exact hfω (Sum.inl (w, i))
    · exact hfω (Sum.inr (Sum.inr (Sum.inl hh)))

end ArtinGaloisProofs.MatchesRestrictScalars
