import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawPoints
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianTorsionPointCardinality
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianBaseChangeToField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.KrullDimension.FibreSmoothBaseChange
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

noncomputable section

namespace AbelianVarietyTorsionCount

section General

variable {R R' : Type} [CommRing R] [CommRing R']

theorem map_one {X Y T : Scheme.{0}} {fX : X ⟶ Spec (CommRingCat.of R)} {fY : Y ⟶ Spec (CommRingCat.of R')}
    (GX : RelativeGroupLaw R fX) (GY : RelativeGroupLaw R' fY) {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T ⟶ Spec (CommRingCat.of R')}
    (φ : SchemeHomOver t fX → SchemeHomOver t' fY)
    (hφ : ∀ x y : SchemeHomOver t fX, φ (GX.mul t x y) = GY.mul t' (φ x) (φ y)) :
    φ (GX.one t) = GY.one t' := by
  have h : GY.mul t' (φ (GX.one t)) (φ (GX.one t)) = φ (GX.one t) := by rw [← hφ, GX.one_mul]
  calc φ (GX.one t)
      = GY.mul t' (GY.inv t' (φ (GX.one t))) (GY.mul t' (φ (GX.one t)) (φ (GX.one t))) := by
          rw [← GY.mul_assoc, GY.inv_mul_cancel, GY.one_mul]
    _ = GY.one t' := by rw [h, GY.inv_mul_cancel]

theorem map_nsmul {X Y T : Scheme.{0}} {fX : X ⟶ Spec (CommRingCat.of R)} {fY : Y ⟶ Spec (CommRingCat.of R')}
    (GX : RelativeGroupLaw R fX) (GY : RelativeGroupLaw R' fY) {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T ⟶ Spec (CommRingCat.of R')}
    (φ : SchemeHomOver t fX → SchemeHomOver t' fY)
    (hφ : ∀ x y : SchemeHomOver t fX, φ (GX.mul t x y) = GY.mul t' (φ x) (φ y)) (k : ℕ)
    (x : SchemeHomOver t fX) : φ (GX.nsmul t k x) = GY.nsmul t' k (φ x) := by
  induction k with
  | zero => exact map_one GX GY φ hφ
  | succ k ih =>
      change φ (GX.mul t (GX.nsmul t k x) x) = GY.mul t' (GY.nsmul t' k (φ x)) (φ x)
      rw [hφ, ih]

theorem isTorsionPoint_map_iff {X Y T : Scheme.{0}} {fX : X ⟶ Spec (CommRingCat.of R)}
    {fY : Y ⟶ Spec (CommRingCat.of R')}
    (GX : RelativeGroupLaw R fX) (GY : RelativeGroupLaw R' fY) {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T ⟶ Spec (CommRingCat.of R')}
    (φ : SchemeHomOver t fX → SchemeHomOver t' fY) (hinj : Function.Injective φ)
    (hφ : ∀ x y : SchemeHomOver t fX, φ (GX.mul t x y) = GY.mul t' (φ x) (φ y)) (n : ℕ)
    (x : SchemeHomOver t fX) : GY.IsTorsionPoint t' n (φ x) ↔ GX.IsTorsionPoint t n x := by
  rw [RelativeGroupLaw.isTorsionPoint_def, RelativeGroupLaw.isTorsionPoint_def, ← map_nsmul GX GY φ hφ,
    ← map_one GX GY φ hφ]
  exact hinj.eq_iff

end General

section BaseChange

variable {K : Type} [Field K] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of K)}
  (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
  (Ω : Type) [Field Ω] [Algebra K Ω]

abbrev ι (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K Ω))

def toBC (x : SchemeHomOver (ι K Ω) f) : SchemeHomOver (𝟙 (Spec (CommRingCat.of Ω))) (RelativeGroupLaw.baseChangeStr (ι K Ω) f) :=
  RelativeGroupLaw.baseChangePointOfBase (ι K Ω) ⟨x.1, by rw [Category.id_comp]; exact x.2⟩

def ofBC (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of Ω))) (RelativeGroupLaw.baseChangeStr (ι K Ω) f)) :
    SchemeHomOver (ι K Ω) f :=
  ⟨(RelativeGroupLaw.baseChangePointToBase (ι K Ω) y).1, by
    rw [(RelativeGroupLaw.baseChangePointToBase (ι K Ω) y).2, Category.id_comp]⟩

@[scoped simp] theorem ofBaseChangePoint_coe (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of Ω))) (RelativeGroupLaw.baseChangeStr (ι K Ω) f)) :
    (ofBC Ω y : SchemeHomOver (ι K Ω) f).1 = y.1 ≫ pullback.fst f (ι K Ω) := rfl

theorem ofBC_toBC (x : SchemeHomOver (ι K Ω) f) : ofBC Ω (toBC Ω x) = x := by
  apply Subtype.ext
  rw [ofBaseChangePoint_coe]
  change (RelativeGroupLaw.baseChangePointToBase (ι K Ω)
    (RelativeGroupLaw.baseChangePointOfBase (ι K Ω) (⟨x.1, _⟩ : SchemeHomOver (𝟙 _ ≫ ι K Ω) f))).1 = x.1
  rw [RelativeGroupLaw.baseChangePointToBase_ofBase]

theorem toBaseChangePoint_ofBaseChangePoint (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of Ω))) (RelativeGroupLaw.baseChangeStr (ι K Ω) f)) :
    toBC Ω (ofBC Ω y) = y := by
  have h : (⟨(ofBC Ω y).1, by rw [Category.id_comp]; exact (ofBC Ω y).2⟩ : SchemeHomOver (𝟙 _ ≫ ι K Ω) f) =
      RelativeGroupLaw.baseChangePointToBase (ι K Ω) y := Subtype.ext rfl
  change RelativeGroupLaw.baseChangePointOfBase (ι K Ω) _ = y
  rw [h, RelativeGroupLaw.baseChangePointOfBase_toBase]

theorem ofBaseChangePoint_injective : Function.Injective (ofBC (f := f) Ω) := fun y y' h => by
  rw [← toBaseChangePoint_ofBaseChangePoint Ω y, ← toBaseChangePoint_ofBaseChangePoint Ω y', h]

theorem mul_val_congr {T : Scheme.{0}} {u u' : T ⟶ Spec (CommRingCat.of K)}
    (h : u = u') (P Q : SchemeHomOver u f) :
    (L.mul u P Q).1 = (L.mul u' ⟨P.1, by rw [← h]; exact P.2⟩ ⟨Q.1, by rw [← h]; exact Q.2⟩).1 := by
  subst h; rfl

theorem ofBaseChangePoint_mul (y y' : SchemeHomOver (𝟙 (Spec (CommRingCat.of Ω))) (RelativeGroupLaw.baseChangeStr (ι K Ω) f)) :
    ofBC Ω ((L.baseChange (ι K Ω)).mul _ y y') = L.mul _ (ofBC Ω y) (ofBC Ω y') := by
  apply Subtype.ext
  change (RelativeGroupLaw.baseChangePointToBase (ι K Ω) ((L.baseChange (ι K Ω)).mul _ y y')).1 = _
  rw [RelativeGroupLaw.baseChangePointToBase_mul]
  exact mul_val_congr L (Category.id_comp _) _ _

theorem connectedSpace_baseChange (hA : AbelianSchemePropertyBundle K f) :
    ConnectedSpace ↥(RelativeGroupLaw.baseChangeScheme (ι K Ω) f) := by
  have hb := (AbelianSchemePropertyBundle.baseChange_of_field hA (ι K Ω)).connectedFibres

  obtain ⟨s⟩ : Nonempty ↥(Spec (CommRingCat.of Ω)) := inferInstance
  have hs : (RelativeGroupLaw.baseChangeStr (ι K Ω) f).base ⁻¹' {s} = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  have h := hb s
  rw [hs] at h
  exact connectedSpace_iff_univ.mpr h

theorem smoothOfRelativeDimension_baseChange (hA : AbelianSchemePropertyBundle K f) (g : ℕ)
    (hdim : ∀ s : ↥(Spec (CommRingCat.of K)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g) :
    SmoothOfRelativeDimension g (RelativeGroupLaw.baseChangeStr (ι K Ω) f) := by
  have : Smooth f := hA.smooth
  have : Smooth (RelativeGroupLaw.baseChangeStr (ι K Ω) f) := (AbelianSchemePropertyBundle.baseChange_of_field hA (ι K Ω)).smooth
  have := connectedSpace_baseChange Ω hA
  obtain ⟨n, hn⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace (RelativeGroupLaw.baseChangeStr (ι K Ω) f)

  obtain ⟨s⟩ : Nonempty ↥(Spec (CommRingCat.of Ω)) := inferInstance
  have hs : (RelativeGroupLaw.baseChangeStr (ι K Ω) f).base ⁻¹' {s} = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  have exists_place_above₆ := AlgebraicGeometry.topologicalKrullDim_preimage_pullback_snd_eq_of_smooth_of_isConnected (algebraMap K Ω) f
    hA.connectedFibres g hdim s
  have huniv : topologicalKrullDim ↥((RelativeGroupLaw.baseChangeStr (ι K Ω) f).base ⁻¹' {s}) =
      topologicalKrullDim ↥(RelativeGroupLaw.baseChangeScheme (ι K Ω) f) := by
    rw [hs]
    exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph
  have hle := SmoothOfRelativeDimension.topologicalKrullDim_le (RelativeGroupLaw.baseChangeStr (ι K Ω) f) n
  have hge := SmoothOfRelativeDimension.le_topologicalKrullDim (RelativeGroupLaw.baseChangeStr (ι K Ω) f) n
  have heq : (n : WithBot ℕ∞) = g := by
    have h1 : topologicalKrullDim ↥(RelativeGroupLaw.baseChangeScheme (ι K Ω) f) = n := le_antisymm hle hge
    rw [← h1, ← huniv]
    exact exists_place_above₆
  have hng : n = g := by exact_mod_cast heq
  subst hng
  exact hn

private theorem _root_.AbelianVarietyTorsionCount.natCard_torsionBy [IsAlgClosed Ω] (hA : AbelianSchemePropertyBundle K f) (g : ℕ)
    (hdim : ∀ s : ↥(Spec (CommRingCat.of K)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (n : ℕ) (hn : (n : K) ≠ 0) :
    Nat.card (Submodule.torsionBy ℤ (L.AlgPoints hc Ω) (n : ℤ)) = n ^ (2 * g) := by
  have := smoothOfRelativeDimension_baseChange Ω hA g hdim
  have hnΩ : (n : Ω) ≠ 0 := by
    rw [← map_natCast (algebraMap K Ω)]
    exact fun h => hn ((map_eq_zero_iff _ (algebraMap K Ω).injective).1 h)
  have hcount := RelativeGroupLaw.natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero Ω
    (RelativeGroupLaw.baseChangeStr (ι K Ω) f) (L.baseChange (ι K Ω)) (hc.baseChange (ι K Ω))
    (AbelianSchemePropertyBundle.baseChange_of_field hA (ι K Ω)) g n hnΩ
  rw [← hcount, RelativeGroupLaw.AlgPoints.natCard_torsionBy]
  have key : ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of Ω))) (RelativeGroupLaw.baseChangeStr (ι K Ω) f),
      L.IsTorsionPoint (ι K Ω) n (ofBC Ω y) ↔ (L.baseChange (ι K Ω)).IsTorsionPoint (𝟙 _) n y :=
    isTorsionPoint_map_iff (GX := L.baseChange (ι K Ω)) (GY := L) (φ := ofBC Ω) (ofBaseChangePoint_injective Ω)
      (ofBaseChangePoint_mul L Ω) n
  symm
  apply Nat.card_congr
  refine
    { toFun := fun y => ⟨ofBC Ω y.1, ?_⟩
      invFun := fun x => ⟨toBC Ω x.1, ?_⟩
      left_inv := fun y => Subtype.ext (toBaseChangePoint_ofBaseChangePoint Ω y.1)
      right_inv := fun x => Subtype.ext (ofBC_toBC Ω x.1) }
  · rw [RelativeGroupLaw.mem_torsionSubset]
    exact (key y.1).mpr y.2
  · have hx := x.2
    rw [RelativeGroupLaw.mem_torsionSubset] at hx
    rw [← ofBC_toBC Ω x.1] at hx
    exact (key _).mp hx

p2m_export "AbelianVarietyTorsionCount" "natCard_torsionBy"
end BaseChange

end AbelianVarietyTorsionCount
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq.AbelianVarietyTorsionCount"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq.AbelianVarietyTorsionCount"

theorem solution
    {K : Type} [Field K] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of K)}
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of K)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (n : ℕ) (hn : (n : K) ≠ 0) :
    Nat.card (Submodule.torsionBy ℤ (L.AlgPoints hc Ω) (n : ℤ)) = n ^ (2 * g) :=
  AbelianVarietyTorsionCount.natCard_torsionBy L hc Ω hA g hdim n hn
end S_GoodReductionJacobian_RelativeGroupLaw_natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq
end FermatProofs
section


open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq
    {K : Type} [Field K] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of K)}
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of K)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (n : ℕ) (hn : (n : K) ≠ 0) :
    Nat.card (Submodule.torsionBy ℤ (L.AlgPoints hc Ω) (n : ℤ)) = n ^ (2 * g) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq.solution
end
