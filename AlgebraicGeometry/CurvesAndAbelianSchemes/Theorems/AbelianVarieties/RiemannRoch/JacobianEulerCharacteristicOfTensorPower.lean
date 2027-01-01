import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianPushforwardFiltration
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.TorsionTwist
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.SnapperMultivariatePolynomial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianMultiplicationPullbackLineBundle
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.TensorPowerMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorPowerMonoidal
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_pullback_schemeNsmul_eq_pow_mul_eulerChar


universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian TensorProduct"

noncomputable section

namespace IsogenyEulerCharNsmulPullback

p2m_open "AlgebraicGeometry.OModulePresheaf"

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

section Transport

theorem cechFinrank_eq_of_cechEquiv {W W' : Scheme.{u}} {ρ : W ⟶ Spec (.of R)} {ρ' : W' ⟶ Spec (.of R)}
    {F : OModulePresheaf ρ} {G : OModulePresheaf ρ'} {K : W.OrderedAffineCover} {K' : W'.OrderedAffineCover}
    (h0 : Nonempty (F.H0 K ≃ₗ[R] G.H0 K')) (hS : ∀ i : ℕ, Nonempty (F.HSucc K i ≃ₗ[R] G.HSucc K' i)) (i : ℕ) :
    F.cechFinrank K i = G.cechFinrank K' i := by
  cases i with
  | zero => obtain ⟨e⟩ := h0; exact e.finrank_eq
  | succ j => obtain ⟨e⟩ := hS j; exact e.finrank_eq

theorem eulerChar_eq_of_forall_cechFinrank_eq [Nontrivial R] {W W' : Scheme.{u}} {ρ : W ⟶ Spec (.of R)}
    {ρ' : W' ⟶ Spec (.of R)}
    (F : OModulePresheaf ρ) (G : OModulePresheaf ρ') (K : W.OrderedAffineCover) (K' : W'.OrderedAffineCover)
    (h : ∀ i : ℕ, F.cechFinrank K i = G.cechFinrank K' i) : F.eulerChar K = G.eulerChar K' := by
  obtain ⟨-, -, -, hF⟩ := subsingleton_HSucc_and_eulerChar_eq_sum_range_of_card_le F K
  obtain ⟨-, -, -, hG⟩ := subsingleton_HSucc_and_eulerChar_eq_sum_range_of_card_le G K'
  obtain ⟨-, hF⟩ := hF inferInstance
  obtain ⟨-, hG⟩ := hG inferInstance
  rw [hF (max (Fintype.card K.ι) (Fintype.card K'.ι)) (le_max_left _ _),
    hG (max (Fintype.card K.ι) (Fintype.card K'.ι)) (le_max_right _ _)]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

variable {π} [IsSeparated π] (K : V.OrderedAffineCover) {F G : OModulePresheaf π}

theorem eulerChar_eq_of_bijective (φ : AffHom F G) (hφ : ∀ U : V.affineOpens, Function.Bijective (φ.app U)) :
    F.eulerChar K = G.eulerChar K := by
  obtain ⟨h0, hS⟩ := AffHom.nonempty_H0_equiv_and_HSucc_equiv_of_bijective φ hφ K
  rw [eulerChar_def, eulerChar_def]
  exact Finset.sum_congr rfl fun i _ => by rw [cechFinrank_eq_of_cechEquiv h0 hS i]

theorem cechFinite_of_bijective (φ : AffHom F G) (hφ : ∀ U : V.affineOpens, Function.Bijective (φ.app U))
    (hG : G.CechFinite K) : F.CechFinite K := by
  obtain ⟨⟨e0⟩, hS⟩ := AffHom.nonempty_H0_equiv_and_HSucc_equiv_of_bijective φ hφ K
  refine ⟨?_, fun i => ?_⟩
  · have := hG.1; exact Module.Finite.equiv e0.symm
  · have := hG.2 i; obtain ⟨e⟩ := hS i; exact Module.Finite.equiv e.symm

end Transport

section Compare

variable (M N : V.Modules)

abbrev cmp (U : V.Opens) : Γ(M, U) ⊗[Γ(V, U)] Γ(N, U) →ₗ[Γ(V, U)] Γ(M ⊗ N, U) :=
  TensorProduct.lift (Scheme.Modules.tensorSectionsBilin M N U)

theorem cmp_tmul (U : V.Opens) (s : Γ(M, U)) (t : Γ(N, U)) :
    cmp M N U (s ⊗ₜ t) = Scheme.Modules.tensorSections s t := by
  simp [cmp]

def resTw {U U' : V.Opens} (h : U ≤ U') :
    Γ(M, U') ⊗[Γ(V, U')] Γ(N, U') →ₛₗ[(V.presheaf.map (homOfLE h).op).hom] Γ(M, U) ⊗[Γ(V, U)] Γ(N, U) :=
  (ofModules π M).tensorResₛₗ (ofModules π N) h

theorem resTw_tmul {U U' : V.Opens} (h : U ≤ U') (x : Γ(M, U')) (y : Γ(N, U')) :
    resTw π M N h (x ⊗ₜ y) = M.presheaf.map (homOfLE h).op x ⊗ₜ N.presheaf.map (homOfLE h).op y := rfl

theorem cmp_resTw {U U' : V.Opens} (h : U ≤ U') (t : Γ(M, U') ⊗[Γ(V, U')] Γ(N, U')) :
    cmp M N U (resTw π M N h t) = (M ⊗ N).presheaf.map (homOfLE h).op (cmp M N U' t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    rw [resTw_tmul, cmp_tmul, cmp_tmul]
    exact (Scheme.Modules.map_homOfLE_tensorSections h x y).symm
  | add a b ha hb => simp only [map_add, ha, hb]

theorem cmp_res {U U' : V.Opens} (h : U ≤ U') (t : ((ofModules π M).twist N).obj U') :
    cmp M N U (((ofModules π M).twist N).res h t) = (M ⊗ N).presheaf.map (homOfLE h).op (cmp M N U' t) :=
  cmp_resTw π M N h t

def cmpHom : AffHom ((ofModules π M).twist N) (ofModules π (M ⊗ N)) where
  app U :=
    { toFun := cmp M N U.1
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r t => map_smul (cmp M N U.1)
        ((Scheme.TwoAffineOpenCover.algebraOfHom π U.1).algebraMap r) t }
  app_smul U a t := map_smul (cmp M N U.1) a t
  naturality h := LinearMap.ext fun t => cmp_res π M N h t

theorem cmpHom_bijective (hM : (ofModules π M).IsQuasicoherent) (hN : (ofModules π N).IsQuasicoherent)
    (U : V.affineOpens) : Function.Bijective ((cmpHom π M N).app U) :=
  Scheme.Modules.bijective_lift_tensorSectionsBilin_of_isQuasicoherent_monoidalV2 π hM hN U

end Compare

section Comm

variable {π} (F G : OModulePresheaf π)

def commHom : AffHom (F.tensor G) (G.tensor F) where
  app U :=
    { toFun := fun t => TensorProduct.comm Γ(V, U.1) (F.obj U.1) (G.obj U.1) t
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r t => (TensorProduct.comm Γ(V, U.1) (F.obj U.1) (G.obj U.1)).map_smul
        ((Scheme.TwoAffineOpenCover.algebraOfHom π U.1).algebraMap r) t }
  app_smul U a t := (TensorProduct.comm Γ(V, U.1) (F.obj U.1) (G.obj U.1)).map_smul a t
  naturality {U U'} h := by
    refine LinearMap.ext fun t => ?_
    show TensorProduct.comm Γ(V, U.1) (F.obj U.1) (G.obj U.1) (F.tensorResₛₗ G h t) =
      G.tensorResₛₗ F h (TensorProduct.comm Γ(V, U'.1) (F.obj U'.1) (G.obj U'.1) t)
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => rw [tensorResₛₗ_tmul, TensorProduct.comm_tmul, TensorProduct.comm_tmul, tensorResₛₗ_tmul]
    | add a b ha hb => simp only [map_add]; rw [ha, hb]

theorem commHom_bijective (U : V.affineOpens) : Function.Bijective ((commHom F G).app U) :=
  (TensorProduct.comm Γ(V, U.1) (F.obj U.1) (G.obj U.1)).bijective

end Comm

section Zero

variable {π} (G : OModulePresheaf π) (K : V.OrderedAffineCover)

theorem zero_tensor_obj_eq_zero (U : V.Opens) (t : ((zero π).tensor G).obj U) : t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rfl
  | tmul x y => rw [Subsingleton.elim x 0]; exact TensorProduct.zero_tmul _ y
  | add a b ha hb => rw [ha, hb]; exact add_zero _

scoped instance subsingleton_zero_tensor_obj (U : V.Opens) : Subsingleton (((zero π).tensor G).obj U) :=
  ⟨fun a b => by rw [zero_tensor_obj_eq_zero G U a, zero_tensor_obj_eq_zero G U b]⟩

scoped instance subsingleton_zero_tensor_cochain (i : ℕ) : Subsingleton (((zero π).tensor G).cochain K i) :=
  Pi.instSubsingleton

scoped instance subsingleton_zero_tensor_H0 : Subsingleton (((zero π).tensor G).H0 K) :=
  inferInstance

scoped instance subsingleton_zero_tensor_HSucc (i : ℕ) : Subsingleton (((zero π).tensor G).HSucc K i) :=
  (Submodule.Quotient.mk_surjective _).subsingleton

theorem cechFinite_zero_tensor : ((zero π).tensor G).CechFinite K := by
  refine ⟨?_, fun i => ?_⟩
  · exact Module.Finite.of_surjective (0 : R →ₗ[R] ((zero π).tensor G).H0 K) fun x => ⟨0, Subsingleton.elim _ _⟩
  · exact Module.Finite.of_surjective (0 : R →ₗ[R] ((zero π).tensor G).HSucc K i)
      fun x => ⟨0, Subsingleton.elim _ _⟩

theorem cechFinrank_zero_tensor [Nontrivial R] (i : ℕ) : ((zero π).tensor G).cechFinrank K i = 0 := by
  cases i with
  | zero => exact Module.finrank_zero_of_subsingleton
  | succ j => exact Module.finrank_zero_of_subsingleton

theorem eulerChar_zero_tensor [Nontrivial R] : ((zero π).tensor G).eulerChar K = 0 := by
  rw [eulerChar_def]
  exact Finset.sum_eq_zero fun i _ => by rw [cechFinrank_zero_tensor G K i]; simp

end Zero

section OfModules

variable (M : V.Modules)

theorem supportedIn_top : (ofModules π M).SupportedIn ⊤ := by
  intro U hU
  have hU' : ((U : V.Opens) : Set V) = ∅ := by simpa using hU
  have hbot : (U : V.Opens) = ⊥ := TopologicalSpace.Opens.ext (by simpa using hU')
  have : Subsingleton Γ(V, (U : V.Opens)) := by rw [hbot]; infer_instance
  exact Module.subsingleton Γ(V, (U : V.Opens)) _

theorem flat_obj_ofModules
    (htriv : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (U : V.affineOpens) : Module.Flat Γ(V, U.1) ((ofModules π M).obj U.1) := by
  show Module.Flat Γ(V, U.1) Γ(M, U.1)
  have := Scheme.Modules.projective_sections_of_locallyTrivial M htriv U
  exact Module.Flat.of_projective

end OfModules

theorem main
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (n : ℕ) (hn : (n : K) ≠ 0)
    (𝓕 : A.Modules) (h𝓕 : Scheme.Modules.IsInvertible 𝓕)
    (𝓕' : A.Modules) (e : 𝓕' ≅ (Scheme.Modules.pullback (L.schemeNsmul n)).obj 𝓕)
    (𝒦 𝒦' : A.OrderedAffineCover) :
    (OModulePresheaf.ofModules f 𝓕').eulerChar 𝒦' = (n : ℤ) ^ (2 * g) * (OModulePresheaf.ofModules f 𝓕).eulerChar 𝒦 := by
  classical
  have := hA.proper
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (by simp)
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  obtain ⟨-, -, hfinγ, -, -, -⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.isFinite_schemeKerStr_and_finrank_eq_pow_and_finrank_schemeNsmul_eq_pow
      K f L hc hA g n hn0
  have := hfinγ
  have hover : L.schemeNsmul n ≫ f = f := L.schemeNsmul_over n
  have : IsSeparated (L.schemeNsmul n ≫ f) := by rw [hover]; infer_instance

  have h𝓕loc := h𝓕.1
  have h𝓕'loc : ∀ x : A, ∃ (U : A.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj 𝓕' ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) := fun x => by
    obtain ⟨U, hx, ⟨eU⟩⟩ := (h𝓕.pullback (L.schemeNsmul n)).1 x
    exact ⟨U, hx, ⟨(Scheme.Modules.pullback U.ι).mapIso e ≪≫ eU⟩⟩
  have hq𝓕 : (ofModules f 𝓕).IsQuasicoherent := isQuasicoherent_ofModules_of_locallyTrivial f 𝓕 h𝓕loc
  have hc𝓕 : (ofModules f 𝓕).IsCoherent := isCoherent_ofModules_of_locallyTrivial f 𝓕 h𝓕loc
  have hdim : topologicalKrullDim ((⊤ : TopologicalSpace.Closeds A) : Set A) ≤ g :=
    (topologicalKrullDim_subspace_le A _).trans (SmoothOfRelativeDimension.topologicalKrullDim_le f g)

  have hA1 : (ofModules f 𝓕').eulerChar 𝒦' = (ofModules (L.schemeNsmul n ≫ f) 𝓕').eulerChar 𝒦' := by
    rw [hover]
  have hq' : (ofModules (L.schemeNsmul n ≫ f) 𝓕').IsQuasicoherent :=
    isQuasicoherent_ofModules_of_locallyTrivial _ 𝓕' h𝓕'loc
  obtain ⟨h0a, hSa⟩ :=
    nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated (L.schemeNsmul n ≫ f) 𝓕' hq' 𝒦'
      (𝒦.comap (L.schemeNsmul n))
  obtain ⟨h0b, hSb, -⟩ :=
    nonempty_cechEquiv_ofModules_of_iso (L.schemeNsmul n ≫ f) e (𝒦.comap (L.schemeNsmul n))
  obtain ⟨h0c, hSc⟩ :=
    nonempty_cechEquiv_ofModules_pullback_comap_twist_pushforwardUnit f (L.schemeNsmul n) 𝒦 𝓕 h𝓕loc
  have hA2 : (ofModules (L.schemeNsmul n ≫ f) 𝓕').eulerChar 𝒦' =
      ((pushforwardUnit f (L.schemeNsmul n)).tensor (ofModules f 𝓕)).eulerChar 𝒦 :=
    eulerChar_eq_of_forall_cechFinrank_eq _ _ _ _ fun i =>
      ((cechFinrank_eq_of_cechEquiv h0a hSa i).trans (cechFinrank_eq_of_cechEquiv h0b hSb i)).trans
        (cechFinrank_eq_of_cechEquiv h0c hSc i)

  obtain ⟨E, M, hE0, hEd, hstep⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_affSES_filtration_pushforwardUnit_schemeNsmul
      K f L hc hA g n hn
  have hflat : ∀ U : A.affineOpens, Module.Flat Γ(A, U.1) ((ofModules f 𝓕).obj U.1) :=
    flat_obj_ofModules f 𝓕 h𝓕loc

  have exists_opens_agree_mem : ∀ j : ℕ, j < n ^ (2 * g) →
      ((ofModules f (M j)).tensor (ofModules f 𝓕)).eulerChar 𝒦 = (ofModules f 𝓕).eulerChar 𝒦 ∧
        ((ofModules f (M j)).tensor (ofModules f 𝓕)).CechFinite 𝒦 := by
    intro j hj
    obtain ⟨hMinv, ⟨eM⟩, -⟩ := hstep j hj
    have hqM : (ofModules f (M j)).IsQuasicoherent := isQuasicoherent_ofModules_of_locallyTrivial f (M j) hMinv.1
    let φ : AffHom ((ofModules f (M j)).tensor (ofModules f 𝓕)) (ofModules f (𝓕 ⊗ M j)) :=
      (cmpHom f 𝓕 (M j)).comp (commHom (ofModules f (M j)) (ofModules f 𝓕))
    have hφ : ∀ U : A.affineOpens, Function.Bijective (φ.app U) := fun U =>
      (cmpHom_bijective f 𝓕 (M j) hq𝓕 hqM U).comp (commHom_bijective (ofModules f (M j)) (ofModules f 𝓕) U)
    have hinv : Scheme.Modules.IsInvertible (𝓕 ⊗ M j) := h𝓕.tensor_monoidalV2 hMinv
    refine ⟨?_, ?_⟩
    · rw [eulerChar_eq_of_bijective 𝒦 φ hφ]
      exact eulerChar_ofModules_tensor_eq_of_tensorPow_iso_unit f 𝒦 𝓕 hc𝓕 hq𝓕 ⊤ (supportedIn_top f 𝓕) g hdim
        (M j) hMinv.1 n hnpos eM
    · exact cechFinite_of_bijective 𝒦 φ hφ (cechFinite_ofModules_of_locallyTrivial f (𝓕 ⊗ M j) hinv.1 𝒦)

  have hind : ∀ j : ℕ, j ≤ n ^ (2 * g) →
      ((E j).tensor (ofModules f 𝓕)).eulerChar 𝒦 = (j : ℤ) * (ofModules f 𝓕).eulerChar 𝒦 ∧
        ((E j).tensor (ofModules f 𝓕)).CechFinite 𝒦 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hE0]
      exact ⟨by rw [eulerChar_zero_tensor]; simp, cechFinite_zero_tensor _ _⟩
    | succ j ih =>
      intro hj
      have hj' : j < n ^ (2 * g) := hj
      obtain ⟨ihχ, ihfin⟩ := ih hj'.le
      obtain ⟨-, -, ⟨S⟩⟩ := hstep j hj'
      obtain ⟨S', -⟩ := exists_affSES_tensor_of_flat S (ofModules f 𝓕) hflat
      obtain ⟨hχM, hfinM⟩ := exists_opens_agree_mem j hj'
      have hfin : ((E (j + 1)).tensor (ofModules f 𝓕)).CechFinite 𝒦 := cechFinite_of_affSES_mid S' 𝒦 ihfin hfinM
      refine ⟨?_, hfin⟩
      rw [eulerChar_eq_add_of_affSES S' 𝒦 ihfin hfin hfinM, ihχ, hχM]
      push_cast
      ring

  obtain ⟨hχd, -⟩ := hind (n ^ (2 * g)) le_rfl
  rw [hEd] at hχd
  rw [hA1, hA2, hχd, Nat.cast_pow]

end IsogenyEulerCharNsmulPullback
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_pullback_schemeNsmul_eq_pow_mul_eulerChar.IsogenyEulerCharNsmulPullback"

theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (n : ℕ) (hn : (n : K) ≠ 0)
    (𝓕 : A.Modules) (h𝓕 : Scheme.Modules.IsInvertible 𝓕)
    (𝓕' : A.Modules) (e : 𝓕' ≅ (Scheme.Modules.pullback (L.schemeNsmul n)).obj 𝓕)
    (𝒦 𝒦' : A.OrderedAffineCover) :
    (OModulePresheaf.ofModules f 𝓕').eulerChar 𝒦' = (n : ℤ) ^ (2 * g) * (OModulePresheaf.ofModules f 𝓕).eulerChar 𝒦 :=
  IsogenyEulerCharNsmulPullback.main K f L hc hA g n hn 𝓕 h𝓕 𝓕' e 𝒦 𝒦'

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_pullback_schemeNsmul_eq_pow_mul_eulerChar.IsogenyEulerCharNsmulPullback"
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_pullback_schemeNsmul_eq_pow_mul_eulerChar
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.eulerChar_pullback_schemeNsmul_eq_pow_mul_eulerChar
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (n : ℕ) (hn : (n : K) ≠ 0)
    (𝓕 : A.Modules) (h𝓕 : Scheme.Modules.IsInvertible 𝓕)
    (𝓕' : A.Modules) (e : 𝓕' ≅ (Scheme.Modules.pullback (L.schemeNsmul n)).obj 𝓕)
    (𝒦 𝒦' : A.OrderedAffineCover) :
    (OModulePresheaf.ofModules f 𝓕').eulerChar 𝒦' = (n : ℤ) ^ (2 * g) * (OModulePresheaf.ofModules f 𝓕).eulerChar 𝒦 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_pullback_schemeNsmul_eq_pow_mul_eulerChar.solution
end
namespace FermatProofs.S_MvPolynomial_exists_eq_C_mul_X_add_X_pow_of_totalDegree_le_of_forall_eval_eq_pow_mul_eval


namespace R3PolyLemma

open MvPolynomial

theorem eval_bind₁ {σ τ R : Type*} [CommSemiring R] (x : τ → R) (h : σ → MvPolynomial τ R)
    (φ : MvPolynomial σ R) : eval x (bind₁ h φ) = eval (fun i => eval x (h i)) φ :=
  eval₂Hom_bind₁ _ _ _ _

theorem coeff_bind₁_C_mul_X {σ R : Type*} [CommSemiring R] [DecidableEq σ] (c : σ → R)
    (Q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (bind₁ (fun i => C (c i) * X i) Q) = (m.prod fun i e => c i ^ e) * coeff m Q := by
  classical
  have key : ∀ (d : σ →₀ ℕ) (r : R),
      bind₁ (fun i => C (c i) * X i) (monomial d r) = monomial d ((d.prod fun i e => c i ^ e) * r) := by
    intro d r
    rw [bind₁_monomial]
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
    rw [monomial_eq, Finsupp.prod, Finsupp.prod, map_mul]
    ring
  conv_lhs => rw [Q.as_sum, map_sum, CompatibilityTheory.MvPolynomial.coeff_sum]
  simp_rw [key, CompatibilityTheory.MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm, mul_zero]

theorem totalDegree_bind₁_le {σ τ R : Type*} [CommSemiring R] (f : σ → MvPolynomial τ R)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (bind₁ f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hf i))) ?_
  simp_rw [mul_one]
  exact le_totalDegree hd

theorem main (g n : ℕ) (hn : 2 ≤ n) (α β : ℕ) (hαβ : α + β = n ^ 2) (hα : α = β + n)
    (P : MvPolynomial (Fin 2) ℚ) (hP : P.totalDegree ≤ g)
    (h : ∀ a b : ℕ,
      MvPolynomial.eval ![((α * a + β * b : ℕ) : ℚ), ((β * a + α * b : ℕ) : ℚ)] P =
        (n : ℚ) ^ (2 * g) * MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P) :
    ∃ c : ℚ, P = MvPolynomial.C c * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ g := by
  classical

  let φ : Fin 2 → MvPolynomial (Fin 2) ℚ :=
    ![C (α : ℚ) * X 0 + C (β : ℚ) * X 1, C (β : ℚ) * X 0 + C (α : ℚ) * X 1]
  let σ : Fin 2 → MvPolynomial (Fin 2) ℚ :=
    ![C (1 / 2 : ℚ) * (X 0 + X 1), C (1 / 2 : ℚ) * (X 0 - X 1)]
  let τ : Fin 2 → MvPolynomial (Fin 2) ℚ := ![X 0 + X 1, X 0 - X 1]
  let ψ : Fin 2 → MvPolynomial (Fin 2) ℚ := fun i => C (![((n : ℚ) ^ 2), (n : ℚ)] i) * X i
  let Q : MvPolynomial (Fin 2) ℚ := bind₁ σ P

  have h1 : bind₁ φ P = C ((n : ℚ) ^ (2 * g)) * P := by
    apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℚ))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro x hx
    obtain ⟨a, ha⟩ := hx 0 (Set.mem_univ _)
    obtain ⟨b, hb⟩ := hx 1 (Set.mem_univ _)
    have hx' : x = ![(a : ℚ), (b : ℚ)] := by
      funext i; fin_cases i <;> simp [← ha, ← hb]
    subst hx'
    have hpt : (fun i => eval ![(a : ℚ), (b : ℚ)] (φ i)) =
        ![((α * a + β * b : ℕ) : ℚ), ((β * a + α * b : ℕ) : ℚ)] := by
      funext i; fin_cases i <;> simp [φ] <;> push_cast
    rw [map_mul, eval_C, ← h a b, eval_bind₁, hpt]

  have h2 : C (1 / 2 : ℚ) * 2 = (1 : MvPolynomial (Fin 2) ℚ) := by
    rw [← map_ofNat (C : ℚ →+* MvPolynomial (Fin 2) ℚ) 2, ← map_mul]
    norm_num
  have hαβ' : C (α : ℚ) + C (β : ℚ) = (C ((n : ℚ) ^ 2) : MvPolynomial (Fin 2) ℚ) := by
    rw [← map_add, ← Nat.cast_add, hαβ, Nat.cast_pow]
  have hα' : C (α : ℚ) = (C (β : ℚ) + C (n : ℚ) : MvPolynomial (Fin 2) ℚ) := by
    rw [← map_add, ← Nat.cast_add, ← hα]
  have hτσ : (fun i => bind₁ τ (σ i)) = X := by
    funext i; fin_cases i
    · simp only [σ, τ, Fin.zero_eta, Matrix.cons_val_zero, map_mul, bind₁_C_right, map_add, bind₁_X_right,
        Matrix.cons_val_one]
      linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * h2
    · simp only [σ, τ, Fin.mk_one, Matrix.cons_val_zero, map_mul, bind₁_C_right, map_sub, bind₁_X_right,
        Matrix.cons_val_one]
      linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * h2
  have hPQ : P = bind₁ τ Q := by
    show P = bind₁ τ (bind₁ σ P)
    rw [bind₁_bind₁, hτσ, bind₁_X_left]
    rfl
  have hρ : (fun i => bind₁ ψ (σ i)) = fun i => bind₁ σ (φ i) := by
    funext i; fin_cases i
    · simp only [σ, φ, ψ, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_add,
        bind₁_C_right, bind₁_X_right]
      linear_combination (-(C (1 / 2 : ℚ) * X 0 : MvPolynomial (Fin 2) ℚ)) * hαβ' +
        (-(C (1 / 2 : ℚ) * X 1 : MvPolynomial (Fin 2) ℚ)) * hα'
    · simp only [σ, φ, ψ, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_add,
        map_sub, bind₁_C_right, bind₁_X_right]
      linear_combination (-(C (1 / 2 : ℚ) * X 0 : MvPolynomial (Fin 2) ℚ)) * hαβ' +
        (C (1 / 2 : ℚ) * X 1 : MvPolynomial (Fin 2) ℚ) * hα'

  have h3 : bind₁ ψ Q = C ((n : ℚ) ^ (2 * g)) * Q := by
    show bind₁ ψ (bind₁ σ P) = C ((n : ℚ) ^ (2 * g)) * bind₁ σ P
    rw [bind₁_bind₁, hρ, ← bind₁_bind₁, h1, map_mul, bind₁_C_right]

  have hQσ : Q.totalDegree ≤ g := by
    refine (totalDegree_bind₁_le σ (fun i => ?_) P).trans hP
    fin_cases i
    · simp only [σ, Fin.zero_eta, Matrix.cons_val_zero]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;> exact (totalDegree_X _).le
    · simp only [σ, Fin.mk_one, Matrix.cons_val_one]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> exact (totalDegree_X _).le
  have hcoef : ∀ m : Fin 2 →₀ ℕ, coeff m Q ≠ 0 → m = Finsupp.single 0 g := by
    intro m hm
    have hdeg : m 0 + m 1 ≤ g := by
      have := le_totalDegree (CompatibilityTheory.MvPolynomial.mem_support_iff.2 hm)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
      exact this.trans hQσ
    have hsc := congrArg (coeff m) h3
    rw [show ψ = fun i => C (![((n : ℚ) ^ 2), (n : ℚ)] i) * X i from rfl, coeff_bind₁_C_mul_X,
      CompatibilityTheory.MvPolynomial.coeff_C_mul, Finsupp.prod_pow, Fin.prod_univ_two] at hsc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsc
    rw [← pow_mul, ← pow_add] at hsc
    have hexp : (n : ℚ) ^ (2 * m 0 + m 1) = (n : ℚ) ^ (2 * g) := mul_right_cancel₀ hm hsc
    have hexp' : 2 * m 0 + m 1 = 2 * g := by
      have := (pow_right_injective₀ (by positivity : (0 : ℚ) < n) (by
        have : (2 : ℚ) ≤ n := by exact_mod_cast hn
        exact ne_of_gt (by linarith))) hexp
      exact this
    have h0 : m 0 = g := by omega
    have h1' : m 1 = 0 := by omega
    ext i; fin_cases i
    · simp [h0]
    · simp [h1']

  set c : ℚ := coeff (Finsupp.single 0 g) Q with hc
  have hQ : Q = C c * X 0 ^ g := by
    rw [C_mul_X_pow_eq_monomial]
    ext m
    rw [CompatibilityTheory.MvPolynomial.coeff_monomial]
    split_ifs with hm
    · rw [← hm, hc]
    · by_contra hq
      exact hm (hcoef m hq).symm
  refine ⟨c, ?_⟩
  rw [hPQ, hQ, map_mul, bind₁_C_right, map_pow, bind₁_X_right]
  rfl

end R3PolyLemma

theorem solution
    (g n : ℕ) (hn : 2 ≤ n) (α β : ℕ) (hαβ : α + β = n ^ 2) (hα : α = β + n)
    (P : MvPolynomial (Fin 2) ℚ) (hP : P.totalDegree ≤ g)
    (h : ∀ a b : ℕ,
      MvPolynomial.eval ![((α * a + β * b : ℕ) : ℚ), ((β * a + α * b : ℕ) : ℚ)] P =
        (n : ℚ) ^ (2 * g) * MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P) :
    ∃ c : ℚ, P = MvPolynomial.C c * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ g :=
  R3PolyLemma.main g n hn α β hαβ hα P hP h
end S_MvPolynomial_exists_eq_C_mul_X_add_X_pow_of_totalDegree_le_of_forall_eval_eq_pow_mul_eval
end FermatProofs


theorem MvPolynomial.exists_eq_C_mul_X_add_X_pow_of_totalDegree_le_of_forall_eval_eq_pow_mul_eval
    (g n : ℕ) (hn : 2 ≤ n) (α β : ℕ) (hαβ : α + β = n ^ 2) (hα : α = β + n)
    (P : MvPolynomial (Fin 2) ℚ) (hP : P.totalDegree ≤ g)
    (h : ∀ a b : ℕ,
      MvPolynomial.eval ![((α * a + β * b : ℕ) : ℚ), ((β * a + α * b : ℕ) : ℚ)] P =
        (n : ℚ) ^ (2 * g) * MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P) :
    ∃ c : ℚ, P = MvPolynomial.C c * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ g := by p2m_exact_reverting @_root_.FermatProofs.S_MvPolynomial_exists_eq_C_mul_X_add_X_pow_of_totalDegree_le_of_forall_eval_eq_pow_mul_eval.solution
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensorPow_tensor_tensorPow_eq


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

universe u

namespace SnapperTwoVariable

open AlgebraicGeometry

theorem eulerChar_eq_of_equiv {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
    (F G : OModulePresheaf π) (K : V.OrderedAffineCover)
    (h0 : Nonempty (F.H0 K ≃ₗ[R] G.H0 K)) (hs : ∀ i : ℕ, Nonempty (F.HSucc K i ≃ₗ[R] G.HSucc K i)) :
    F.eulerChar K = G.eulerChar K := by
  rw [OModulePresheaf.eulerChar_def, OModulePresheaf.eulerChar_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  cases i with
  | zero => rw [OModulePresheaf.cechFinrank_zero, OModulePresheaf.cechFinrank_zero]; exact h0.some.finrank_eq
  | succ i => rw [OModulePresheaf.cechFinrank_succ, OModulePresheaf.cechFinrank_succ]; exact (hs i).some.finrank_eq

theorem toSkeleton_tensorPow {V : Scheme.{u}} (M : V.Modules) (n : ℕ) :
    toSkeleton (M.tensorPow n) = toSkeleton M ^ n := by
  induction n with
  | zero => rw [Scheme.Modules.tensorPow_zero, pow_zero]; exact (Skeleton.one_eq).symm
  | succ n ih => rw [Scheme.Modules.tensorPow_succ, Skeleton.toSkeleton_tensorObj, ih, pow_succ]

end SnapperTwoVariable

open SnapperTwoVariable in
theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) (M₀ M₁ : A.Modules)
    (h₀ : Scheme.Modules.IsInvertible M₀) (h₁ : Scheme.Modules.IsInvertible M₁) :
    ∃ P : MvPolynomial (Fin 2) ℚ, P.totalDegree ≤ g ∧
      ∀ a b : ℕ, (((OModulePresheaf.ofModules f (M₀.tensorPow a ⊗ M₁.tensorPow b)).eulerChar 𝒦 : ℤ) : ℚ) =
        MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P := by
  classical
  have : IsProper f := hA.proper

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

  obtain ⟨P, hPdeg, hP⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensor_eq_monoidalV2
      f 𝒦 (𝟙_ A.Modules) hcoh hqc ⊤ hY g hd (ι := Fin 2) ![M₀, M₁] (fun i => by fin_cases i <;> assumption)
  refine ⟨P, hPdeg, fun a b => ?_⟩
  have hsk : toSkeleton (M₀.tensorPow a ⊗ M₁.tensorPow b) * ∏ i, toSkeleton (![M₀, M₁] i) ^ (0 : Fin 2 → ℕ) i =
      ∏ i, toSkeleton (![M₀, M₁] i) ^ ![a, b] i := by
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Skeleton.toSkeleton_tensorObj, toSkeleton_tensorPow]
  have h := hP ![a, b] 0 (M₀.tensorPow a ⊗ M₁.tensorPow b) hsk

  have hiso := AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso f
    (λ_ (M₀.tensorPow a ⊗ M₁.tensorPow b)) 𝒦
  rw [eulerChar_eq_of_equiv _ _ 𝒦 hiso.1 hiso.2.1] at h
  rw [h]
  congr 2
  funext i
  fin_cases i <;> simp
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensorPow_tensor_tensorPow_eq
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensorPow_tensor_tensorPow_eq
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) (M₀ M₁ : A.Modules)
    (h₀ : Scheme.Modules.IsInvertible M₀) (h₁ : Scheme.Modules.IsInvertible M₁) :
    ∃ P : MvPolynomial (Fin 2) ℚ, P.totalDegree ≤ g ∧
      ∀ a b : ℕ, (((OModulePresheaf.ofModules f (M₀.tensorPow a ⊗ M₁.tensorPow b)).eulerChar 𝒦 : ℤ) : ℚ) =
        MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensorPow_tensor_tensorPow_eq.solution
end
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nonempty_pullback_schemeNsmul_tensorPow_tensor_tensorPow_iso_monoidalV2


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

universe u

namespace NsmulPullbackTensorPow
p2m_open "AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"

variable {X : Scheme.{u}}

noncomputable def powAdd (L : X.Modules) (m : ℕ) : ∀ n : ℕ, L.tensorPow (m + n) ≅ L.tensorPow m ⊗ L.tensorPow n
  | 0 => (ρ_ (L.tensorPow m)).symm
  | n + 1 => tensorIso (powAdd L m n) (Iso.refl L) ≪≫ α_ _ _ _

noncomputable def powCongr {L L' : X.Modules} (e : L ≅ L') : ∀ n : ℕ, L.tensorPow n ≅ L'.tensorPow n
  | 0 => Iso.refl _
  | n + 1 => tensorIso (powCongr e n) e

noncomputable def powMul (L : X.Modules) (p : ℕ) : ∀ q : ℕ, (L.tensorPow p).tensorPow q ≅ L.tensorPow (p * q)
  | 0 => Iso.refl _
  | q + 1 => tensorIso (powMul L p q) (Iso.refl _) ≪≫ (powAdd L (p * q) p).symm

noncomputable def modulesTensorTensorTensorComm (A B C D : X.Modules) : (A ⊗ B) ⊗ (C ⊗ D) ≅ (A ⊗ C) ⊗ (B ⊗ D) :=
  α_ A B (C ⊗ D) ≪≫ whiskerLeftIso A ((α_ B C D).symm ≪≫ whiskerRightIso (β_ B C) D ≪≫ α_ C B D) ≪≫ (α_ A C (B ⊗ D)).symm

noncomputable def powTensor (L N : X.Modules) : ∀ n : ℕ, (L ⊗ N).tensorPow n ≅ L.tensorPow n ⊗ N.tensorPow n
  | 0 => (λ_ _).symm
  | n + 1 => tensorIso (powTensor L N n) (Iso.refl _) ≪≫ modulesTensorTensorTensorComm _ _ _ _

end NsmulPullbackTensorPow

theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (n a b : ℕ) :
    Nonempty ((Scheme.Modules.pullback (L.schemeNsmul n)).obj
        (M.tensorPow a ⊗ ((Scheme.Modules.pullback (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1).obj M).tensorPow b) ≅
      M.tensorPow ((n * n + n) / 2 * a + (n * n - n) / 2 * b) ⊗
        ((Scheme.Modules.pullback (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1).obj M).tensorPow
          ((n * n - n) / 2 * a + (n * n + n) / 2 * b)) := by
  classical

  set i : A ⟶ A := (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1 with hi
  set N : A ⟶ A := L.schemeNsmul n with hN
  set iM : A.Modules := (Scheme.Modules.pullback i).obj M with hiM

  have hii : i ≫ i = 𝟙 A := by
    let := L.pointGroup f
    have hinvnat : ∀ (x : SchemeHomOver f f) (ψ : A ⟶ A) (hψ : ψ ≫ f = f),
        GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv f x) =
          L.inv f (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
      intro x ψ hψ
      have h1 : L.mul f (GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv f x))
          (GoodReductionJacobian.schemeHomOverComp ψ hψ x) = L.one f := by
        rw [← L.mul_natural f f ψ hψ, L.inv_mul_cancel, L.one_natural f f ψ hψ]
      exact eq_inv_of_mul_eq_one_left h1
    have hj2 : i ≫ f = f := (L.inv f ⟨𝟙 A, Category.id_comp f⟩).2
    have hcomp : GoodReductionJacobian.schemeHomOverComp i hj2 ⟨𝟙 A, Category.id_comp f⟩ =
        L.inv f ⟨𝟙 A, Category.id_comp f⟩ := by
      apply Subtype.ext
      rw [GoodReductionJacobian.schemeHomOverComp_coe, Category.comp_id]
    have key := hinvnat ⟨𝟙 A, Category.id_comp f⟩ i hj2
    rw [hcomp] at key
    have key' := congrArg Subtype.val key
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at key'

    rw [key']
    have : L.inv f (L.inv f ⟨𝟙 A, Category.id_comp f⟩) = ⟨𝟙 A, Category.id_comp f⟩ := inv_inv _
    rw [this]

  have eII : (Scheme.Modules.pullback i).obj iM ≅ M :=
    (Scheme.Modules.pullbackComp i i).app M ≪≫ (Scheme.Modules.pullbackCongr hii).app M ≪≫
      (Scheme.Modules.pullbackId A).app M

  obtain ⟨μ1⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.nonempty_pullback_schemeNsmul_iso_tensorPow_tensor_pullback_inv_tensorPow_monoidalV2
      K f L hc hA M hM n
  obtain ⟨μ2⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.nonempty_pullback_schemeNsmul_iso_tensorPow_tensor_pullback_inv_tensorPow_monoidalV2
      K f L hc hA iM (hM.pullback i) n
  obtain ⟨p1⟩ := AlgebraicGeometry.Scheme.Modules.nonempty_pullback_tensorPow_iso_monoidalV2 N M a
  obtain ⟨p2⟩ := AlgebraicGeometry.Scheme.Modules.nonempty_pullback_tensorPow_iso_monoidalV2 N iM b
  refine ⟨?_⟩
  refine Scheme.Modules.pullbackTensorObjIso N (M.tensorPow a) (iM.tensorPow b) ≪≫ ?_
  refine tensorIso
    (p1 ≪≫ NsmulPullbackTensorPow.powCongr μ1 a ≪≫ NsmulPullbackTensorPow.powTensor _ _ a ≪≫
      tensorIso (NsmulPullbackTensorPow.powMul M ((n * n + n) / 2) a) (NsmulPullbackTensorPow.powMul iM ((n * n - n) / 2) a))
    (p2 ≪≫ NsmulPullbackTensorPow.powCongr (μ2 ≪≫ tensorIso (Iso.refl _) (NsmulPullbackTensorPow.powCongr eII ((n * n - n) / 2))) b ≪≫
      NsmulPullbackTensorPow.powTensor _ _ b ≪≫
      tensorIso (NsmulPullbackTensorPow.powMul iM ((n * n + n) / 2) b) (NsmulPullbackTensorPow.powMul M ((n * n - n) / 2) b) ≪≫ β_ _ _) ≪≫ ?_

  exact NsmulPullbackTensorPow.modulesTensorTensorTensorComm _ _ _ _ ≪≫
    tensorIso (NsmulPullbackTensorPow.powAdd M ((n * n + n) / 2 * a) ((n * n - n) / 2 * b)).symm
      (NsmulPullbackTensorPow.powAdd iM ((n * n - n) / 2 * a) ((n * n + n) / 2 * b)).symm
end S_GoodReductionJacobian_RelativeGroupLaw_nonempty_pullback_schemeNsmul_tensorPow_tensor_tensorPow_iso_monoidalV2
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.nonempty_pullback_schemeNsmul_tensorPow_tensor_tensorPow_iso_monoidalV2
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (n a b : ℕ) :
    Nonempty ((Scheme.Modules.pullback (L.schemeNsmul n)).obj
        (M.tensorPow a ⊗ ((Scheme.Modules.pullback (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1).obj M).tensorPow b) ≅
      M.tensorPow ((n * n + n) / 2 * a + (n * n - n) / 2 * b) ⊗
        ((Scheme.Modules.pullback (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1).obj M).tensorPow
          ((n * n - n) / 2 * a + (n * n + n) / 2 * b)) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nonempty_pullback_schemeNsmul_tensorPow_tensor_tensorPow_iso_monoidalV2.solution
end
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_forall_eulerChar_tensorPow_eq_mul_pow


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

universe u

namespace RiemannRochMonomialReduction

variable (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
  (L : RelativeGroupLaw K f)

noncomputable abbrev negA : A ⟶ A := (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1

noncomputable abbrev N (M : A.Modules) (a b : ℕ) : A.Modules :=
  M.tensorPow a ⊗ ((Scheme.Modules.pullback (negA K f L)).obj M).tensorPow b

noncomputable abbrev χ (𝒦 : A.OrderedAffineCover) (M : A.Modules) : ℤ :=
  (OModulePresheaf.ofModules f M).eulerChar 𝒦


theorem exists_two_le_natCast_ne_zero : ∃ n : ℕ, 2 ≤ n ∧ (n : K) ≠ 0 := by
  by_cases h2 : ((2 : ℕ) : K) = 0
  · refine ⟨3, by norm_num, ?_⟩
    intro h3
    have h32 : ((3 : ℕ) : K) - ((2 : ℕ) : K) = 1 := by push_cast; norm_num
    rw [h2, h3, sub_zero] at h32
    exact zero_ne_one h32
  · exact ⟨2, le_rfl, h2⟩

theorem alpha_beta (n : ℕ) :
    (n * n + n) / 2 + (n * n - n) / 2 = n ^ 2 ∧ (n * n + n) / 2 = (n * n - n) / 2 + n := by
  have hle : n ≤ n * n := Nat.le_mul_self n
  have he1 : Even (n * n + n) := by
    have : n * n + n = n * (n + 1) := by ring
    rw [this]; exact Nat.even_mul_succ_self n
  have he2 : Even (n * n - n) := by
    have : n * n - n = n * (n - 1) := by rw [mul_tsub, mul_one]
    rw [this]; exact Nat.even_mul_pred_self n
  have h1 : 2 * ((n * n + n) / 2) = n * n + n := Nat.two_mul_div_two_of_even he1
  have h2 : 2 * ((n * n - n) / 2) = n * n - n := Nat.two_mul_div_two_of_even he2
  rw [pow_two]
  generalize (n * n + n) / 2 = α at h1
  generalize (n * n - n) / 2 = β at h2
  generalize n * n = m at hle h1 h2
  omega

theorem chi_congr (𝒦 : A.OrderedAffineCover) {M M' : A.Modules} (e : M ≅ M') :
    χ K f 𝒦 M = χ K f 𝒦 M' := by
  have h := AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso f e 𝒦
  obtain ⟨⟨e0⟩, eS, -⟩ := h
  have hci : ∀ i : ℕ, (OModulePresheaf.ofModules f M).cechFinrank 𝒦 i =
      (OModulePresheaf.ofModules f M').cechFinrank 𝒦 i := by
    intro i
    cases i with
    | zero =>
      rw [OModulePresheaf.cechFinrank_zero, OModulePresheaf.cechFinrank_zero]
      exact e0.finrank_eq
    | succ j =>
      obtain ⟨ej⟩ := eS j
      rw [OModulePresheaf.cechFinrank_succ, OModulePresheaf.cechFinrank_succ]
      exact ej.finrank_eq
  show (OModulePresheaf.ofModules f M).eulerChar 𝒦 = (OModulePresheaf.ofModules f M').eulerChar 𝒦
  simp only [OModulePresheaf.eulerChar_def, hci]

theorem snapper_two_variables (hA : AbelianSchemePropertyBundle K f) (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    ∃ P : MvPolynomial (Fin 2) ℚ, P.totalDegree ≤ g ∧
      ∀ a b : ℕ, ((χ K f 𝒦 (N K f L M a b) : ℤ) : ℚ) = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P := by
  exact GoodReductionJacobian.AbelianSchemePropertyBundle.exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensorPow_tensor_tensorPow_eq
    K f L hA g 𝒦 M ((Scheme.Modules.pullback (negA K f L)).obj M) hM (hM.pullback _)

theorem pullback_schemeNsmul_N (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (n a b : ℕ) :
    Nonempty ((Scheme.Modules.pullback (L.schemeNsmul n)).obj (N K f L M a b) ≅
      N K f L M ((n * n + n) / 2 * a + (n * n - n) / 2 * b) ((n * n - n) / 2 * a + (n * n + n) / 2 * b)) := by
  exact GoodReductionJacobian.RelativeGroupLaw.nonempty_pullback_schemeNsmul_tensorPow_tensor_tensorPow_iso_monoidalV2
    K f L hc hA M hM n a b

theorem isInvertible_N (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (a b : ℕ) :
    Scheme.Modules.IsInvertible (N K f L M a b) := by
  exact (hM.tensorPow_monoidalV2 a).tensor_monoidalV2 ((hM.pullback (negA K f L)).tensorPow_monoidalV2 b)

theorem nonempty_N_zero_iso (M : A.Modules) (m : ℕ) : Nonempty (N K f L M m 0 ≅ M.tensorPow m) := by
  rw [show N K f L M m 0 = (M.tensorPow m ⊗ 𝟙_ A.Modules) from rfl]
  exact ⟨ρ_ _⟩


end RiemannRochMonomialReduction

open RiemannRochMonomialReduction in
theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    ∃ χ₁ : ℤ, ∀ n : ℕ, (OModulePresheaf.ofModules f (M.tensorPow n)).eulerChar 𝒦 = χ₁ * (n : ℤ) ^ g := by
  classical
  obtain ⟨n, hn2, hnK⟩ := exists_two_le_natCast_ne_zero K
  obtain ⟨P, hPdeg, hP⟩ := snapper_two_variables K f L hA g 𝒦 M hM
  obtain ⟨hαβ, hα⟩ := alpha_beta n

  have exists_pow_mul_mem₂ : ∀ a b : ℕ,
      MvPolynomial.eval ![(((n * n + n) / 2 * a + (n * n - n) / 2 * b : ℕ) : ℚ),
          (((n * n - n) / 2 * a + (n * n + n) / 2 * b : ℕ) : ℚ)] P =
        (n : ℚ) ^ (2 * g) * MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P := by
    intro a b
    obtain ⟨e⟩ := pullback_schemeNsmul_N K f L hc hA M hM n a b
    have hI := GoodReductionJacobian.AbelianSchemePropertyBundle.eulerChar_pullback_schemeNsmul_eq_pow_mul_eulerChar
      K f L hc hA g n hnK (N K f L M a b) (isInvertible_N K f L M hM a b)
      (N K f L M ((n * n + n) / 2 * a + (n * n - n) / 2 * b) ((n * n - n) / 2 * a + (n * n + n) / 2 * b)) e.symm 𝒦 𝒦
    rw [← hP, ← hP]
    have hI' : ((χ K f 𝒦 (N K f L M ((n * n + n) / 2 * a + (n * n - n) / 2 * b)
        ((n * n - n) / 2 * a + (n * n + n) / 2 * b)) : ℤ) : ℚ)
        = (((n : ℤ) ^ (2 * g) * χ K f 𝒦 (N K f L M a b) : ℤ) : ℚ) := by exact_mod_cast hI
    rw [hI']
    push_cast
    ring
  obtain ⟨c, hPc⟩ :=
    MvPolynomial.exists_eq_C_mul_X_add_X_pow_of_totalDegree_le_of_forall_eval_eq_pow_mul_eval
      g n hn2 ((n * n + n) / 2) ((n * n - n) / 2) hαβ hα P hPdeg exists_pow_mul_mem₂

  have hval : ∀ m : ℕ, ((χ K f 𝒦 (M.tensorPow m) : ℤ) : ℚ) = c * (m : ℚ) ^ g := by
    intro m
    obtain ⟨e0⟩ := nonempty_N_zero_iso K f L M m
    rw [← chi_congr K f 𝒦 e0, hP m 0, hPc]
    simp [MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine ⟨χ K f 𝒦 (M.tensorPow 1), fun m => ?_⟩
  have h1 := hval 1
  have hm := hval m
  simp only [Nat.cast_one, one_pow, mul_one] at h1
  have : ((χ K f 𝒦 (M.tensorPow m) : ℤ) : ℚ) = ((χ K f 𝒦 (M.tensorPow 1) * (m : ℤ) ^ g : ℤ) : ℚ) := by
    push_cast; rw [hm, h1]
  exact_mod_cast this
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_forall_eulerChar_tensorPow_eq_mul_pow
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_forall_eulerChar_tensorPow_eq_mul_pow
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    ∃ χ₁ : ℤ, ∀ n : ℕ, (OModulePresheaf.ofModules f (M.tensorPow n)).eulerChar 𝒦 = χ₁ * (n : ℤ) ^ g := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_forall_eulerChar_tensorPow_eq_mul_pow.solution
end
