import ArtinConjecture.GaloisFields.Families.ComplexIndependence.IntertwinedEndomorphisms
import ArtinConjecture.GaloisFields.Statements.FamilyComplexes.ComparisonAndCount
import ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RamifiedPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam NumberField IsDedekindDomain
open HomologicalComplex (homologyMap cyclesMap)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainHomotopyLifting
variable {B : Base} {D : Datum B} {c : Coef B}

abbrev OperatorIndex (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) : Type :=
  (PlaceOutsideLevel D n × Fin D.N) ⊕ PlaceOutsideLevel D n ⊕ RamifiedHeckeFunction D c W0 ⊕ {γ : DworkFamily.St.AbsGaloisRat // GalK D γ ∧ GalK D γ⁻¹}

theorem not_mem_both_place_sets (D : Datum B) (n : ℕ) (w : RamanujanSelberg.Pl D.K) (hP : D.LiesAbovePlaceSet₂ D.P w) (hR : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : False := by
  obtain ⟨v, hv, hw⟩ := hP
  obtain ⟨v', hv', hw'⟩ := hR
  obtain rfl := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hw hw'
  unfold Datum.AuxiliaryPlaceSet₂ at hv'
  split at hv'
  · exact hv'.elim
  · obtain ⟨i, rfl⟩ := hv'
    exact D.qS i n (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv)

theorem Rn_finite (D : Datum B) (n : ℕ) : (D.AuxiliaryPlaceSet₂ n).Finite := by
  unfold Datum.AuxiliaryPlaceSet₂
  split
  exacts [Set.finite_empty, Set.finite_range _]

variable {W0 : BasicWeightData D}
def opM (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) : OperatorIndex D c W0 n → ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)
  | Sum.inl (w, i) => C.opT n (T D c n w (i.val + 1))
  | Sum.inr (Sum.inl w) => C.opT n (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)))
  | Sum.inr (Sum.inr (Sum.inl h)) => C.opH n h
  | Sum.inr (Sum.inr (Sum.inr γ)) => C.opG n γ.1

theorem operatorMatrix_isChain (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) : ∀ ω, IsChain (C.d n) (opM C n ω)
  | Sum.inl (w, i) => C.opT_isChain n _
  | Sum.inr (Sum.inl w) => C.opT_isChain n _
  | Sum.inr (Sum.inr (Sum.inl h)) => C.opHc n h
  | Sum.inr (Sum.inr (Sum.inr γ)) => C.opGc n γ.1

def opB (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (ω : OperatorIndex D c W0 n) :
    C.base n (Ideal.Quotient.mk 𝔞) ⟶ C.base n (Ideal.Quotient.mk 𝔞) := C.opA n 𝔞 _ (operatorMatrix_isChain C n ω)

theorem nice_base (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) {m : ℕ} (hm : ∀ i, m < i → C.rk n i = 0) :
    Nice (C.base n (Ideal.Quotient.mk 𝔞)) m := by
  refine ⟨fun j => ?_, fun j hj x => ?_⟩
  · change Module.Projective (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (Fin (C.rk n j) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
    infer_instance
  · funext a
    exact absurd (lt_of_lt_of_eq a.2 (hm j hj)) (Nat.not_lt_zero _)

variable {R : Type} [CommRing R] {P X : CochainComplex (ModuleCat.{0} R) ℕ}

theorem cohomologyEnd_smul₂ (r : R) (φ : X ⟶ X) (i : ℕ) : hm (r • φ) i = r • hm φ i := by
  refine LinearMap.ext fun η => ?_
  obtain ⟨c, rfl⟩ := class_surj X i η
  change (homologyMap (r • φ) i).hom _ = r • (homologyMap φ i).hom _
  rw [(class_map (r • φ) i c).1, (class_map φ i c).1, ← map_smul]
  congr 1
  refine iCycles_inj X i ?_
  rw [map_smul, (class_map (r • φ) i c).2, (class_map φ i c).2]
  rfl

theorem fittingInvertiblePart_smul {M : Type} [AddCommGroup M] [Module R M] (s : Rˣ) (u : M →ₗ[R] M) : fittingInvertiblePart ((s : R) • u) = fittingInvertiblePart u := by
  refine iInf_congr fun k => ?_
  rw [smul_pow]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    exact ⟨((s : R) ^ k) • y, by rw [map_smul, LinearMap.smul_apply]⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨(((s⁻¹ : Rˣ) : R) ^ k) • y, ?_⟩
    rw [LinearMap.smul_apply, map_smul, smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]

theorem finite_homology {Y : CochainComplex (ModuleCat.{0} R) ℕ} (h : ∀ i, Finite (Y.X i)) (e : HomotopyEquiv X Y) (i : ℕ) :
    Finite (X.homology i) := by
  have := h i
  have : Finite (Y.cycles i) := Finite.of_injective _ (iCycles_inj Y i)
  have : Finite (Y.homology i) := Finite.of_surjective _ (class_surj Y i)
  exact Finite.of_injective _ (e.toHomologyIso i).toLinearEquiv.injective

theorem finite_Cc (hops : OpsIn2) (h2 : ∀ B : Base, DescendedLatticeFreeSpanning (B := B)) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (hD : D.Neat)
    (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (hfin : Finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (cc : ℕ) (h1 : 1 ≤ cc) (i : ℕ) :
    Finite ((LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)).homology i) := by
  obtain ⟨h6, h6b, -, -, -, -, -, -, -, -, -, -, hL⟩ := hops
  obtain ⟨w, hw, htf⟩ := hD
  obtain ⟨-, hopen, hcpt⟩ := h6 B D n cc h1
  obtain ⟨Y, top, -, hY, ⟨e⟩⟩ := hL B D _ (coefficientModuleRep D c W0 n 𝔞 cc) (h6b B D n cc w hw htf) hopen hcpt
  have := (h2 B D c W0).2.1
  have : Finite (LatticeCoefficientModule D c W0 n 𝔞) := Module.finite_of_finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
  refine finite_homology (fun j => ?_) e i
  obtain ⟨r, s, t, hts⟩ := hY j
  exact Finite.of_injective s (Function.LeftInverse.injective (g := t) fun x => LinearMap.congr_fun hts x)

end ArtinGaloisProofs.CochainHomotopyLifting
