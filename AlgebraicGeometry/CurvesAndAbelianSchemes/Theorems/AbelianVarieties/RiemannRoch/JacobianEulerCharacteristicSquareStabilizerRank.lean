import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.FieldBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.ExistsOfCompactSmall
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundleCohomology.MumfordBundleEulerCharacteristic
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.IsoInvariance
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicOfTensorPower
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_iso_mumfordBundle_tensor_pullback_snd_iso_pullback


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    ∃ σ : pullback f f ≅ pullback f f,
      σ.hom ≫ pullback.fst f f = pullback.fst f f ∧ σ.hom ≫ pullback.snd f f = addMor f L ∧
      Nonempty (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj M ≅
        (Scheme.Modules.pullback σ.hom).obj
          ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M) ⊗
            (Scheme.Modules.pullback (pullback.snd f f)).obj M)) := by
  have := Polarisation.isIso_lift_fst_addMor f L
  let σ : pullback f f ≅ pullback f f :=
    asIso (pullback.lift (pullback.fst f f) (addMor f L) (addMor_over f L).symm)
  have hσ1 : σ.hom ≫ pullback.fst f f = pullback.fst f f := pullback.lift_fst _ _ _
  have hσ2 : σ.hom ≫ pullback.snd f f = addMor f L := pullback.lift_snd _ _ _
  obtain ⟨-, ⟨εM⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 hM
  refine ⟨σ, hσ1, hσ2, ⟨?_⟩⟩

  have e2 : (Scheme.Modules.pullback (pullback.snd f f)).obj (Scheme.Modules.dual M) ⊗
      (Scheme.Modules.pullback (pullback.snd f f)).obj M ≅ 𝟙_ _ :=
    (Scheme.Modules.pullbackTensorObjIso (pullback.snd f f) (Scheme.Modules.dual M) M).symm ≪≫
      (Scheme.Modules.pullback (pullback.snd f f)).mapIso (β_ _ _ ≪≫ εM) ≪≫
      Scheme.Modules.pullbackTensorUnitObjIso (pullback.snd f f)

  have c1 : (Scheme.Modules.pullback σ.hom).obj ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M)) ≅
      (Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M) :=
    (Scheme.Modules.pullbackComp σ.hom (pullback.fst f f)).app _ ≪≫ (Scheme.Modules.pullbackCongr hσ1).app _
  have c2 : (Scheme.Modules.pullback σ.hom).obj ((Scheme.Modules.pullback (pullback.snd f f)).obj M) ≅
      (Scheme.Modules.pullback (addMor f L)).obj M :=
    (Scheme.Modules.pullbackComp σ.hom (pullback.snd f f)).app _ ≪≫ (Scheme.Modules.pullbackCongr hσ2).app _

  have lhs : mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj M ≅
      (Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M) ⊗
        (Scheme.Modules.pullback (addMor f L)).obj M :=
    α_ _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ (α_ _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ e2) ≪≫ ρ_ _)) ≪≫ β_ _ _

  have rhs : (Scheme.Modules.pullback σ.hom).obj
      ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M) ⊗
        (Scheme.Modules.pullback (pullback.snd f f)).obj M) ≅
      (Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M) ⊗
        (Scheme.Modules.pullback (addMor f L)).obj M :=
    Scheme.Modules.pullbackTensorObjIso σ.hom _ _ ≪≫ (c1 ⊗ᵢ c2)
  exact lhs ≪≫ rhs.symm
end S_AlgebraicGeometry_Polarisation_exists_iso_mumfordBundle_tensor_pullback_snd_iso_pullback
end FermatProofs
section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.exists_iso_mumfordBundle_tensor_pullback_snd_iso_pullback
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    ∃ σ : pullback f f ≅ pullback f f,
      σ.hom ≫ pullback.fst f f = pullback.fst f f ∧ σ.hom ≫ pullback.snd f f = addMor f L ∧
      Nonempty (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj M ≅
        (Scheme.Modules.pullback σ.hom).obj
          ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M) ⊗
            (Scheme.Modules.pullback (pullback.snd f f)).obj M)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_iso_mumfordBundle_tensor_pullback_snd_iso_pullback.solution
end

namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_eulerChar_ofModules_pullback_eq_of_iso_over


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

theorem solution
    (K : Type) [Field K] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of K)) [IsProper π]
    (σ : X ≅ X) (hσ : σ.hom ≫ π = π) (N : X.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 𝒦' : X.OrderedAffineCover) :
    (OModulePresheaf.ofModules π ((Scheme.Modules.pullback σ.hom).obj N)).eulerChar 𝒦' =
      (OModulePresheaf.ofModules π N).eulerChar 𝒦 := by
  have hid : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (CommRingCat.of K)) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id]
    exact Spec.map_id _
  have hsq : IsPullback σ.hom π π (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
    rw [hid]
    exact IsPullback.of_horiz_isIso ⟨by rw [hσ, Category.comp_id]⟩
  exact OModulePresheaf.eulerChar_pullback_eq_eulerChar_of_isPullback_of_field K K π π σ.hom hsq N hN 𝒦 𝒦'
end S_AlgebraicGeometry_OModulePresheaf_eulerChar_ofModules_pullback_eq_of_iso_over
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem AlgebraicGeometry.OModulePresheaf.eulerChar_ofModules_pullback_eq_of_iso_over
    (K : Type) [Field K] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of K)) [IsProper π]
    (σ : X ≅ X) (hσ : σ.hom ≫ π = π) (N : X.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 𝒦' : X.OrderedAffineCover) :
    (OModulePresheaf.ofModules π ((Scheme.Modules.pullback σ.hom).obj N)).eulerChar 𝒦' =
      (OModulePresheaf.ofModules π N).eulerChar 𝒦 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_eulerChar_ofModules_pullback_eq_of_iso_over.solution
end

namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_eulerChar_ofModules_tensor_pullback_eq_mul_of_isProper


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

namespace KunnethCauchyProduct

theorem cauchy (N : ℕ) (a b : ℕ → ℤ) (hab : ∀ i j, N ≤ i + j → a i * b j = 0) :
    ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), a i * b (n - i) =
      (∑ i ∈ Finset.range N, a i) * (∑ j ∈ Finset.range N, b j) := by
  rw [Finset.sum_range_diag_flip N (fun i j => a i * b j), Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i < N := Finset.mem_range.mp hi
  apply Finset.sum_subset (Finset.range_mono (Nat.sub_le N i))
  intro j hj hj'
  apply hab
  simp only [Finset.mem_range, not_lt] at hj hj'
  omega

end KunnethCauchyProduct

theorem solution
    {K : Type} [Field K] {X Y : Scheme.{0}}
    (πX : X ⟶ Spec (CommRingCat.of K)) (πY : Y ⟶ Spec (CommRingCat.of K)) [IsProper πX] [IsProper πY]
    (F : X.Modules) (hF : Scheme.Modules.IsInvertible F)
    (G : Y.Modules) (hG : Scheme.Modules.IsInvertible G)
    (𝔘 : X.OrderedAffineCover) (𝔙 : Y.OrderedAffineCover) (𝔚 : (pullback πX πY).OrderedAffineCover) :
    (OModulePresheaf.ofModules (pullback.fst πX πY ≫ πX)
        ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗
          (Scheme.Modules.pullback (pullback.snd πX πY)).obj G)).eulerChar 𝔚 =
      (OModulePresheaf.ofModules πX F).eulerChar 𝔘 * (OModulePresheaf.ofModules πY G).eulerChar 𝔙 := by

  have hK := OModulePresheaf.cechFinrank_tensor_pullback_eq_sum_mul_of_isProper πX πY F hF G hG 𝔘 𝔙 𝔚
  obtain ⟨-, -, -, hX⟩ := OModulePresheaf.subsingleton_HSucc_and_eulerChar_eq_sum_range_of_card_le
    (OModulePresheaf.ofModules πX F) 𝔘
  obtain ⟨-, -, -, hY⟩ := OModulePresheaf.subsingleton_HSucc_and_eulerChar_eq_sum_range_of_card_le
    (OModulePresheaf.ofModules πY G) 𝔙
  obtain ⟨-, -, -, hW⟩ := OModulePresheaf.subsingleton_HSucc_and_eulerChar_eq_sum_range_of_card_le
    (OModulePresheaf.ofModules (pullback.fst πX πY ≫ πX)
      ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗
        (Scheme.Modules.pullback (pullback.snd πX πY)).obj G)) 𝔚
  obtain ⟨hX0, hXχ⟩ := hX inferInstance
  obtain ⟨hY0, hYχ⟩ := hY inferInstance
  obtain ⟨-, hWχ⟩ := hW inferInstance

  rw [hWχ (Fintype.card 𝔘.ι + Fintype.card 𝔙.ι + Fintype.card 𝔚.ι) (by omega),
    hXχ (Fintype.card 𝔘.ι + Fintype.card 𝔙.ι + Fintype.card 𝔚.ι) (by omega),
    hYχ (Fintype.card 𝔘.ι + Fintype.card 𝔙.ι + Fintype.card 𝔚.ι) (by omega)]

  have key : ∀ n : ℕ,
      (-1 : ℤ) ^ n * ((OModulePresheaf.ofModules (pullback.fst πX πY ≫ πX)
          ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗
            (Scheme.Modules.pullback (pullback.snd πX πY)).obj G)).cechFinrank 𝔚 n : ℤ) =
        ∑ i ∈ Finset.range (n + 1),
          ((-1 : ℤ) ^ i * ((OModulePresheaf.ofModules πX F).cechFinrank 𝔘 i : ℤ)) *
            ((-1 : ℤ) ^ (n - i) * ((OModulePresheaf.ofModules πY G).cechFinrank 𝔙 (n - i) : ℤ)) := by
    intro n
    rw [hK n]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hs : (-1 : ℤ) ^ n = (-1) ^ i * (-1) ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
    rw [hs]; ring
  simp_rw [key]
  refine KunnethCauchyProduct.cauchy _ (fun i => (-1 : ℤ) ^ i * ((OModulePresheaf.ofModules πX F).cechFinrank 𝔘 i : ℤ))
    (fun j => (-1 : ℤ) ^ j * ((OModulePresheaf.ofModules πY G).cechFinrank 𝔙 j : ℤ)) ?_
  intro i j hij
  by_cases hi : Fintype.card 𝔘.ι ≤ i
  · simp [hX0 i hi]
  · have hj : Fintype.card 𝔙.ι ≤ j := by omega
    simp [hY0 j hj]
end S_AlgebraicGeometry_OModulePresheaf_eulerChar_ofModules_tensor_pullback_eq_mul_of_isProper
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem AlgebraicGeometry.OModulePresheaf.eulerChar_ofModules_tensor_pullback_eq_mul_of_isProper
    {K : Type} [Field K] {X Y : Scheme.{0}}
    (πX : X ⟶ Spec (CommRingCat.of K)) (πY : Y ⟶ Spec (CommRingCat.of K)) [IsProper πX] [IsProper πY]
    (F : X.Modules) (hF : Scheme.Modules.IsInvertible F)
    (G : Y.Modules) (hG : Scheme.Modules.IsInvertible G)
    (𝔘 : X.OrderedAffineCover) (𝔙 : Y.OrderedAffineCover) (𝔚 : (pullback πX πY).OrderedAffineCover) :
    (OModulePresheaf.ofModules (pullback.fst πX πY ≫ πX)
        ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗
          (Scheme.Modules.pullback (pullback.snd πX πY)).obj G)).eulerChar 𝔚 =
      (OModulePresheaf.ofModules πX F).eulerChar 𝔘 * (OModulePresheaf.ofModules πY G).eulerChar 𝔙 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_eulerChar_ofModules_tensor_pullback_eq_mul_of_isProper.solution
end

namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_mul_eulerChar_dual_eq_neg_one_pow_mul_finrank_of_forall_iff_isInStabilizer


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x) :
    (OModulePresheaf.ofModules f M).eulerChar 𝒦 * (OModulePresheaf.ofModules f (Scheme.Modules.dual M)).eulerChar 𝒦 =
      (-1) ^ g * ((κ ≫ f).finrank (IsLocalRing.closedPoint K) : ℤ) := by
  have : IsProper f := hA.proper
  have : IsProper (pullback.fst f f ≫ f) := inferInstance
  have : CompactSpace ↥(pullback f f) := QuasiCompact.compactSpace_of_compactSpace (pullback.fst f f ≫ f)
  obtain ⟨𝔚⟩ := Scheme.nonempty_orderedAffineCover_of_compactSpace (pullback f f)
  obtain ⟨σ, hσ1, -, ⟨eΛ⟩⟩ := AlgebraicGeometry.Polarisation.exists_iso_mumfordBundle_tensor_pullback_snd_iso_pullback f L M hM
  have hdinv : Scheme.Modules.IsInvertible (Scheme.Modules.dual M) := (Scheme.Modules.IsInvertible.dual_monoidalV2 hM).1
  have hKun := AlgebraicGeometry.OModulePresheaf.eulerChar_ofModules_tensor_pullback_eq_mul_of_isProper
    f f (Scheme.Modules.dual M) hdinv M hM 𝒦 𝒦 𝔚
  have hσ : σ.hom ≫ (pullback.fst f f ≫ f) = pullback.fst f f ≫ f := by rw [← Category.assoc, hσ1]
  have hFG : Scheme.Modules.IsInvertible
      ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M) ⊗
        (Scheme.Modules.pullback (pullback.snd f f)).obj M) :=
    Scheme.Modules.IsInvertible.tensor_monoidalV2 (Scheme.Modules.IsInvertible.pullback _ hdinv)
      (Scheme.Modules.IsInvertible.pullback _ hM)
  have hAut := AlgebraicGeometry.OModulePresheaf.eulerChar_ofModules_pullback_eq_of_iso_over K (pullback.fst f f ≫ f)
    σ hσ _ hFG 𝔚 𝔚
  have hIso := OModulePresheaf.eulerChar_ofModules_eq_of_iso (pullback.fst f f ≫ f) _ _ eΛ 𝔚
  have hEF := AlgebraicGeometry.Polarisation.eulerChar_mumfordBundle_tensor_pullback_snd_eq_neg_one_pow_mul_finrank_of_forall_iff_isInStabilizer
    K f L hc hA g M hM κ hκ hfin hK M hM 𝔚
  rw [mul_comm, ← hKun, ← hAut, ← hIso, hEF]
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_mul_eulerChar_dual_eq_neg_one_pow_mul_finrank_of_forall_iff_isInStabilizer
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.eulerChar_mul_eulerChar_dual_eq_neg_one_pow_mul_finrank_of_forall_iff_isInStabilizer
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x) :
    (OModulePresheaf.ofModules f M).eulerChar 𝒦 * (OModulePresheaf.ofModules f (Scheme.Modules.dual M)).eulerChar 𝒦 =
      (-1) ^ g * ((κ ≫ f).finrank (IsLocalRing.closedPoint K) : ℤ) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_mul_eulerChar_dual_eq_neg_one_pow_mul_finrank_of_forall_iff_isInStabilizer.solution
end
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_dual_eq_neg_one_pow_mul_eulerChar


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

namespace ChiDualAux

p2m_open "Polynomial AlgebraicGeometry.Polynomial"

noncomputable def spec (F : MvPolynomial (Fin 1) ℚ) : ℚ[X] :=
  MvPolynomial.aeval (fun _ => Polynomial.X) F

theorem eval_spec (F : MvPolynomial (Fin 1) ℚ) (m : ℚ) :
    (spec F).eval m = MvPolynomial.eval (fun _ => m) F := by
  unfold spec
  rw [MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  have h1 : (Polynomial.evalRingHom m).comp (algebraMap ℚ ℚ[X]) = RingHom.id ℚ := by
    ext x; simp
  rw [h1]
  show MvPolynomial.eval₂ (RingHom.id ℚ) _ F = MvPolynomial.eval₂ (RingHom.id ℚ) _ F
  congr 1
  funext i
  simp

p2m_open "AlgebraicGeometry.OModulePresheaf~tensor~zero" in

theorem eulerChar_congr {k : Type} [Field k] {V : Scheme.{0}} (π : V ⟶ Spec (.of k)) {M M' : V.Modules}
    (e : M ≅ M') (K : V.OrderedAffineCover) :
    (ofModules π M).eulerChar K = (ofModules π M').eulerChar K := by
  obtain ⟨⟨e0⟩, hS, -⟩ := OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso π e K
  have h : ∀ i, (ofModules π M).cechFinrank K i = (ofModules π M').cechFinrank K i := by
    intro i
    cases i with
    | zero => exact e0.finrank_eq
    | succ j => obtain ⟨e⟩ := hS j; exact e.finrank_eq
  rw [eulerChar_def, eulerChar_def]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

theorem toSkeleton_tensorPow {V : Scheme.{0}} (M : V.Modules) (n : ℕ) :
    toSkeleton (M.tensorPow n) = toSkeleton M ^ n := by
  induction n with
  | zero => rw [Scheme.Modules.tensorPow_zero, pow_zero]; exact (Skeleton.one_eq).symm
  | succ n ih => rw [Scheme.Modules.tensorPow_succ, Skeleton.toSkeleton_tensorObj, ih, pow_succ]

end ChiDualAux

open ChiDualAux in
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    (OModulePresheaf.ofModules f (Scheme.Modules.dual M)).eulerChar 𝒦 =
      (-1) ^ g * (OModulePresheaf.ofModules f M).eulerChar 𝒦 := by
  classical
  have : IsProper f := hA.proper

  obtain ⟨χ₁, hχ⟩ := AbelianSchemePropertyBundle.exists_forall_eulerChar_tensorPow_eq_mul_pow K f L hc hA g 𝒦 M hM
  have hχM : (OModulePresheaf.ofModules f M).eulerChar 𝒦 = χ₁ := by
    have h1 := hχ 1
    rw [Nat.cast_one, one_pow, mul_one] at h1
    rw [← h1]
    exact eulerChar_congr f (Scheme.Modules.tensorPowOneIso M).symm 𝒦

  have htriv : ∀ x : A, ∃ (U : A.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj (𝟙_ A.Modules) ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :=
    fun x => ⟨⊤, trivial, ⟨Scheme.Modules.pullbackTensorUnitObjIso (⊤ : A.Opens).ι⟩⟩
  have hcoh := OModulePresheaf.isCoherent_ofModules_of_locallyTrivial f (𝟙_ A.Modules) htriv
  have hqc := OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial f (𝟙_ A.Modules) htriv
  have hY : (OModulePresheaf.ofModules f (𝟙_ A.Modules)).SupportedIn ⊤ := by
    intro U hU
    have hUbot : (U : A.Opens) = ⊥ := by
      apply le_bot_iff.1; intro y hy
      have : y ∈ ((U : A.Opens) : Set A) ∩ ((⊤ : TopologicalSpace.Closeds A) : Set A) := ⟨hy, trivial⟩
      rw [hU] at this; exact this
    have hring : Subsingleton (A.presheaf.obj (Opposite.op (U : A.Opens))) := by
      rw [hUbot]
      exact CommRingCat.subsingleton_of_isTerminal (A.sheaf.isTerminalOfEmpty)
    exact Module.subsingleton (A.presheaf.obj (Opposite.op (U : A.Opens))) _
  have hd : topologicalKrullDim (⊤ : TopologicalSpace.Closeds A) ≤ g :=
    (topologicalKrullDim_subspace_le A _).trans (AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_le f g)
  obtain ⟨P, -, hP⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensor_eq_monoidalV2
      f 𝒦 (𝟙_ A.Modules) hcoh hqc ⊤ hY g hd (ι := Fin 1) (fun _ => M) (fun _ => hM)

  have hnat : ∀ n : ℕ, (spec P).eval (n : ℚ) = (χ₁ : ℚ) * (n : ℚ) ^ g := by
    intro n
    have hsk : toSkeleton (M.tensorPow n) * ∏ i : Fin 1, toSkeleton ((fun _ : Fin 1 => M) i) ^ (0 : Fin 1 → ℕ) i =
        ∏ i : Fin 1, toSkeleton ((fun _ : Fin 1 => M) i) ^ (fun _ : Fin 1 => n) i := by
      simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Fin.prod_univ_one, toSkeleton_tensorPow]
    have h := hP (fun _ => n) 0 (M.tensorPow n) hsk
    rw [eulerChar_congr f (λ_ (M.tensorPow n)) 𝒦, hχ n] at h
    rw [eval_spec]
    simp only [Pi.zero_apply, Nat.cast_zero, sub_zero] at h
    rw [← h]
    push_cast
    ring
  have hQ : spec P = Polynomial.C (χ₁ : ℚ) * Polynomial.X ^ g := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_of_injective_forall_mem (f := (Nat.cast : ℕ → ℚ)) Nat.cast_injective fun n => ?_
    show (spec P).eval (n : ℚ) = (Polynomial.C (χ₁ : ℚ) * Polynomial.X ^ g).eval (n : ℚ)
    rw [hnat n, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

  obtain ⟨eMd⟩ := hM.dual_monoidalV2.2
  have hsk' : toSkeleton (Scheme.Modules.dual M) * ∏ i : Fin 1, toSkeleton ((fun _ : Fin 1 => M) i) ^ (fun _ : Fin 1 => 1) i =
      ∏ i : Fin 1, toSkeleton ((fun _ : Fin 1 => M) i) ^ (0 : Fin 1 → ℕ) i := by
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, pow_one, Fin.prod_univ_one]
    rw [mul_comm, ← Skeleton.toSkeleton_tensorObj, congr_toSkeleton_of_iso eMd, ← Skeleton.one_eq]
  have hdual := hP 0 (fun _ => 1) (Scheme.Modules.dual M) hsk'
  rw [eulerChar_congr f (λ_ (Scheme.Modules.dual M)) 𝒦] at hdual
  simp only [Pi.zero_apply, Nat.cast_zero, Nat.cast_one, zero_sub] at hdual
  rw [← eval_spec, hQ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hdual

  rw [hχM]
  have : ((OModulePresheaf.ofModules f (Scheme.Modules.dual M)).eulerChar 𝒦 : ℚ) = (((-1) ^ g * χ₁ : ℤ) : ℚ) := by
    rw [hdual]; push_cast; ring
  exact_mod_cast this
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_dual_eq_neg_one_pow_mul_eulerChar
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.eulerChar_dual_eq_neg_one_pow_mul_eulerChar
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    (OModulePresheaf.ofModules f (Scheme.Modules.dual M)).eulerChar 𝒦 =
      (-1) ^ g * (OModulePresheaf.ofModules f M).eulerChar 𝒦 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_dual_eq_neg_one_pow_mul_eulerChar.solution
end

namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_sq_eq_finrank_of_forall_iff_isInStabilizer_type0


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x) :
    ((OModulePresheaf.ofModules f M).eulerChar 𝒦) ^ 2 = ((κ ≫ f).finrank (IsLocalRing.closedPoint K) : ℤ) := by
  have h1 := GoodReductionJacobian.AbelianSchemePropertyBundle.eulerChar_mul_eulerChar_dual_eq_neg_one_pow_mul_finrank_of_forall_iff_isInStabilizer
    K f L hc hA g 𝒦 M hM κ hκ hfin hK
  have h2 := GoodReductionJacobian.AbelianSchemePropertyBundle.eulerChar_dual_eq_neg_one_pow_mul_eulerChar
    K f L hc hA g 𝒦 M hM
  rw [h2] at h1
  have h3 : ((-1 : ℤ) ^ g) * ((OModulePresheaf.ofModules f M).eulerChar 𝒦) ^ 2 =
      ((-1 : ℤ) ^ g) * ((κ ≫ f).finrank (IsLocalRing.closedPoint K) : ℤ) := by
    rw [← h1]; ring
  exact mul_left_cancel₀ (pow_ne_zero g (by norm_num)) h3
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_sq_eq_finrank_of_forall_iff_isInStabilizer_type0
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.eulerChar_sq_eq_finrank_of_isInStabilizer_iff_universe_zero
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x) :
    ((OModulePresheaf.ofModules f M).eulerChar 𝒦) ^ 2 = ((κ ≫ f).finrank (IsLocalRing.closedPoint K) : ℤ) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_sq_eq_finrank_of_forall_iff_isInStabilizer_type0.solution
end
