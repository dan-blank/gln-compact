import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.IffMumfordBundleTrivial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RiemannForm
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.TranslateTensorDual
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_schemeNsmul_iso_tensorPow_of_forall_pullback_translate_iso_monoidalV2


noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace PicZeroNsmul

variable {X : Scheme.{0}}

def isoOfTensorInv {Xm P Q : X.Modules} (e : Xm ⊗ P ≅ 𝟙_ X.Modules) (e' : P ⊗ Q ≅ 𝟙_ X.Modules) : Xm ≅ Q :=
  calc Xm ≅ Xm ⊗ 𝟙_ X.Modules := (ρ_ _).symm
    _ ≅ Xm ⊗ (P ⊗ Q) := whiskerLeftIso _ e'.symm
    _ ≅ (Xm ⊗ P) ⊗ Q := (α_ _ _ _).symm
    _ ≅ 𝟙_ X.Modules ⊗ Q := whiskerRightIso e _
    _ ≅ Q := λ_ _

def dualPairIso {A' B' Am Bm : X.Modules} (eA : Am ⊗ A' ≅ 𝟙_ X.Modules) (eB : Bm ⊗ B' ≅ 𝟙_ X.Modules) :
    (A' ⊗ B') ⊗ (Am ⊗ Bm) ≅ 𝟙_ X.Modules :=
  calc (A' ⊗ B') ⊗ (Am ⊗ Bm) ≅ (Am ⊗ Bm) ⊗ (A' ⊗ B') := β_ _ _
    _ ≅ Am ⊗ (Bm ⊗ (A' ⊗ B')) := α_ _ _ _
    _ ≅ Am ⊗ ((Bm ⊗ A') ⊗ B') := whiskerLeftIso _ (α_ _ _ _).symm
    _ ≅ Am ⊗ ((A' ⊗ Bm) ⊗ B') := whiskerLeftIso _ (whiskerRightIso (β_ _ _) _)
    _ ≅ Am ⊗ (A' ⊗ (Bm ⊗ B')) := whiskerLeftIso _ (α_ _ _ _)
    _ ≅ Am ⊗ (A' ⊗ 𝟙_ X.Modules) := whiskerLeftIso _ (whiskerLeftIso _ eB)
    _ ≅ Am ⊗ A' := whiskerLeftIso _ (ρ_ _)
    _ ≅ 𝟙_ X.Modules := eA

end PicZeroNsmul

open PicZeroNsmul in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (hN0 : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      Nonempty ((Scheme.Modules.pullback (L.translate x)).obj N ≅ N))
    (n : ℕ) :
    Nonempty ((Scheme.Modules.pullback (L.schemeNsmul n)).obj N ≅ N.tensorPow n) := by
  classical
  let Φ : ℕ → (A.Modules ⥤ A.Modules) := fun m => Scheme.Modules.pullback (L.schemeNsmul m)
  let D := Scheme.Modules.dual N
  obtain ⟨hDinv, ⟨eN⟩⟩ := hN.dual_monoidalV2

  obtain ⟨eΛ⟩ := (AlgebraicGeometry.Polarisation.inPicZero_iff_nonempty_mumfordBundle_iso_unit k f L hc hA N hN).1 ⟨hN, hN0⟩

  have hsec : ∀ m : ℕ, Nonempty ((Φ (m + 1)).obj N ⊗ ((Φ m).obj D ⊗ D) ≅ 𝟙_ A.Modules) := by
    intro m
    let s : A ⟶ pullback f f := pullback.lift (L.schemeNsmul m) (𝟙 A) (by rw [L.schemeNsmul_over, Category.id_comp])
    have hs1 : s ≫ pullback.fst f f = L.schemeNsmul m := pullback.lift_fst _ _ _
    have hs2 : s ≫ pullback.snd f f = 𝟙 A := pullback.lift_snd _ _ _
    have hsf : s ≫ (pullback.fst f f ≫ f) = f := by rw [← Category.assoc, hs1, L.schemeNsmul_over]
    have hs3 : s ≫ addMor f L = L.schemeNsmul (m + 1) := by
      have hnat := L.mul_natural (pullback.fst f f ≫ f) f s hsf ⟨pullback.fst f f, rfl⟩
        ⟨pullback.snd f f, pullback.condition.symm⟩
      have e1 : schemeHomOverComp s hsf ⟨pullback.fst f f, rfl⟩ = L.nsmul f m RelativeGroupLaw.idPoint :=
        Subtype.ext hs1
      have e2 : schemeHomOverComp s hsf ⟨pullback.snd f f, pullback.condition.symm⟩ = RelativeGroupLaw.idPoint :=
        Subtype.ext hs2
      rw [e1, e2, ← RelativeGroupLaw.nsmul_succ] at hnat
      exact congrArg Subtype.val hnat

    let Ps := Scheme.Modules.pullback s
    have e0 : Ps.obj (mumfordBundle f L N) ≅ 𝟙_ A.Modules := Ps.mapIso eΛ ≪≫ Scheme.Modules.pullbackTensorUnitObjIso s
    refine ⟨?_ ≪≫ e0⟩
    symm
    calc Ps.obj (mumfordBundle f L N)
        ≅ Ps.obj ((Scheme.Modules.pullback (addMor f L)).obj N) ⊗
            Ps.obj ((Scheme.Modules.pullback (pullback.fst f f)).obj D ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj D) :=
          Scheme.Modules.pullbackTensorObjIso s _ _
      _ ≅ Ps.obj ((Scheme.Modules.pullback (addMor f L)).obj N) ⊗
            (Ps.obj ((Scheme.Modules.pullback (pullback.fst f f)).obj D) ⊗ Ps.obj ((Scheme.Modules.pullback (pullback.snd f f)).obj D)) :=
          whiskerLeftIso _ (Scheme.Modules.pullbackTensorObjIso s _ _)
      _ ≅ (Scheme.Modules.pullback (s ≫ addMor f L)).obj N ⊗
            ((Scheme.Modules.pullback (s ≫ pullback.fst f f)).obj D ⊗ (Scheme.Modules.pullback (s ≫ pullback.snd f f)).obj D) :=
          ((Scheme.Modules.pullbackComp s (addMor f L)).app N) ⊗ᵢ
            (((Scheme.Modules.pullbackComp s (pullback.fst f f)).app D) ⊗ᵢ ((Scheme.Modules.pullbackComp s (pullback.snd f f)).app D))
      _ ≅ (Φ (m + 1)).obj N ⊗ ((Φ m).obj D ⊗ (Scheme.Modules.pullback (𝟙 A)).obj D) :=
          ((Scheme.Modules.pullbackCongr hs3).app N) ⊗ᵢ
            (((Scheme.Modules.pullbackCongr hs1).app D) ⊗ᵢ ((Scheme.Modules.pullbackCongr hs2).app D))
      _ ≅ (Φ (m + 1)).obj N ⊗ ((Φ m).obj D ⊗ D) :=
          whiskerLeftIso _ (whiskerLeftIso _ ((Scheme.Modules.pullbackId A).app D))

  have hrec : ∀ m : ℕ, Nonempty ((Φ (m + 1)).obj N ≅ (Φ m).obj N ⊗ N) := by
    intro m
    obtain ⟨e⟩ := hsec m
    obtain ⟨eDm⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.pullback_dual_monoidalV2 (L.schemeNsmul m) hN

    obtain ⟨-, ⟨eNm⟩⟩ := (hN.pullback (L.schemeNsmul m)).dual_monoidalV2
    have eNm' : (Φ m).obj N ⊗ (Φ m).obj D ≅ 𝟙_ A.Modules := whiskerLeftIso _ eDm ≪≫ eNm
    exact ⟨isoOfTensorInv e (dualPairIso eNm' eN)⟩

  have h1 : L.schemeNsmul 1 = 𝟙 A := congrArg Subtype.val (L.nsmul_one_apply f RelativeGroupLaw.idPoint)
  have hzero : Nonempty ((Φ 0).obj N ≅ 𝟙_ A.Modules) := by
    obtain ⟨e⟩ := hrec 0

    have e1 : N ≅ (Φ 0).obj N ⊗ N :=
      ((Scheme.Modules.pullbackId A).app N).symm ≪≫ ((Scheme.Modules.pullbackCongr h1).app N).symm ≪≫ e
    refine ⟨?_⟩
    calc (Φ 0).obj N ≅ (Φ 0).obj N ⊗ 𝟙_ A.Modules := (ρ_ _).symm
      _ ≅ (Φ 0).obj N ⊗ (N ⊗ D) := whiskerLeftIso _ eN.symm
      _ ≅ ((Φ 0).obj N ⊗ N) ⊗ D := (α_ _ _ _).symm
      _ ≅ N ⊗ D := whiskerRightIso e1.symm _
      _ ≅ 𝟙_ A.Modules := eN

  induction n with
  | zero => obtain ⟨e⟩ := hzero; exact ⟨e⟩
  | succ m ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := hrec m
    exact ⟨e' ≪≫ whiskerRightIso e _⟩
end
end S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_schemeNsmul_iso_tensorPow_of_forall_pullback_translate_iso_monoidalV2
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem AlgebraicGeometry.Scheme.Modules.nonempty_pullback_schemeNsmul_iso_tensorPow_of_forall_pullback_translate_iso_monoidalV2
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (hN0 : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      Nonempty ((Scheme.Modules.pullback (L.translate x)).obj N ≅ N))
    (n : ℕ) :
    Nonempty ((Scheme.Modules.pullback (L.schemeNsmul n)).obj N ≅ N.tensorPow n) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_schemeNsmul_iso_tensorPow_of_forall_pullback_translate_iso_monoidalV2.solution
end
namespace FermatProofs.S_AlgebraicGeometry_RiemannForm_nonempty_tensorPow_pullback_translation_tensor_dual_iso_unit_monoidalV2


noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm"

namespace NPow

variable {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)

theorem nsmul_val_congr {T : Scheme.{0}} {t t' : T ⟶ Spec (CommRingCat.of R)} (h : t = t') (n : ℕ) (x : SchemeHomOver t f) :
    (L.nsmul t' n ⟨x.1, h ▸ x.2⟩).1 = (L.nsmul t n x).1 := by
  subst h; rfl

theorem one_val_congr {T : Scheme.{0}} {t t' : T ⟶ Spec (CommRingCat.of R)} (h : t = t') :
    (L.one t').1 = (L.one t).1 := by
  subst h; rfl

end NPow

open NPow in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (n : ℕ) (Q : L.AlgPoints hc k) (hQ : n • Q = 0) :
    Nonempty (((Scheme.Modules.pullback (translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))).obj 𝓛 ⊗
        Scheme.Modules.dual 𝓛).tensorPow n ≅ 𝟙_ A.Modules) := by
  classical
  set y := RelativeGroupLaw.AlgPoints.toPoint Q with hydef
  let pt : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k) := 𝟙 _
  let y' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := toUnitPt f y
  let D := Scheme.Modules.dual 𝓛
  let N : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f → A.Modules := fun z =>
    (Scheme.Modules.pullback (L.translate z)).obj 𝓛 ⊗ D
  obtain ⟨hDinv, ⟨eD⟩⟩ := h𝓛.dual_monoidalV2

  have mulN : ∀ x z : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      Nonempty (N x ⊗ N z ≅ N (L.mul (𝟙 _) x z)) := by
    intro x z
    obtain ⟨sq⟩ := AlgebraicGeometry.Polarisation.nonempty_pullback_translate_mul_tensor_iso k f L hc hA 𝓛 h𝓛 x z
    let Tx := (Scheme.Modules.pullback (L.translate x)).obj 𝓛
    let Tz := (Scheme.Modules.pullback (L.translate z)).obj 𝓛
    let Txz := (Scheme.Modules.pullback (L.translate (L.mul (𝟙 _) x z))).obj 𝓛
    refine ⟨?_⟩
    calc (Tx ⊗ D) ⊗ (Tz ⊗ D)
        ≅ Tx ⊗ (D ⊗ (Tz ⊗ D)) := α_ _ _ _
      _ ≅ Tx ⊗ ((D ⊗ Tz) ⊗ D) := whiskerLeftIso _ (α_ _ _ _).symm
      _ ≅ Tx ⊗ ((Tz ⊗ D) ⊗ D) := whiskerLeftIso _ (whiskerRightIso (β_ _ _) _)
      _ ≅ Tx ⊗ (Tz ⊗ (D ⊗ D)) := whiskerLeftIso _ (α_ _ _ _)
      _ ≅ (Tx ⊗ Tz) ⊗ (D ⊗ D) := (α_ _ _ _).symm
      _ ≅ (Txz ⊗ 𝓛) ⊗ (D ⊗ D) := whiskerRightIso sq.symm _
      _ ≅ Txz ⊗ (𝓛 ⊗ (D ⊗ D)) := α_ _ _ _
      _ ≅ Txz ⊗ ((𝓛 ⊗ D) ⊗ D) := whiskerLeftIso _ (α_ _ _ _).symm
      _ ≅ Txz ⊗ (𝟙_ A.Modules ⊗ D) := whiskerLeftIso _ (whiskerRightIso eD _)
      _ ≅ Txz ⊗ D := whiskerLeftIso _ (λ_ _)

  have oneN : Nonempty (N (L.one (𝟙 _)) ≅ 𝟙_ A.Modules) := by
    refine ⟨?_⟩
    calc N (L.one (𝟙 _))
        ≅ (Scheme.Modules.pullback (𝟙 A)).obj 𝓛 ⊗ D :=
          whiskerRightIso ((Scheme.Modules.pullbackCongr (L.translate_one)).app 𝓛) _
      _ ≅ 𝓛 ⊗ D := whiskerRightIso ((Scheme.Modules.pullbackId A).app 𝓛) _
      _ ≅ 𝟙_ A.Modules := eD

  have powN : ∀ m : ℕ, Nonempty ((N y').tensorPow m ≅ N (L.nsmul (𝟙 _) m y')) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨e⟩ := oneN
      exact ⟨e.symm⟩
    | succ m ih =>
      obtain ⟨e⟩ := ih
      obtain ⟨e'⟩ := mulN (L.nsmul (𝟙 _) m y') y'
      exact ⟨whiskerRightIso e _ ≪≫ e'⟩

  have htor : L.nsmul (𝟙 _) n y' = L.one (𝟙 _) := by
    have h0 : L.nsmul _ n y = L.one _ := (RelativeGroupLaw.AlgPoints.nsmul_eq_zero_iff n Q).1 hQ
    apply Subtype.ext
    rw [one_val_congr L (specMap_algebraMap_self (k := k)), ← congrArg Subtype.val h0]
    exact nsmul_val_congr L (specMap_algebraMap_self (k := k)) n y
  obtain ⟨e⟩ := powN n
  rw [htor] at e
  obtain ⟨e0⟩ := oneN
  exact ⟨e ≪≫ e0⟩
end
end S_AlgebraicGeometry_RiemannForm_nonempty_tensorPow_pullback_translation_tensor_dual_iso_unit_monoidalV2
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm

theorem AlgebraicGeometry.RiemannForm.nonempty_tensorPow_pullback_translation_tensor_dual_iso_unit_monoidalV2
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (n : ℕ) (Q : L.AlgPoints hc k) (hQ : n • Q = 0) :
    Nonempty (((Scheme.Modules.pullback (translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))).obj 𝓛 ⊗
        Scheme.Modules.dual 𝓛).tensorPow n ≅ 𝟙_ A.Modules) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RiemannForm_nonempty_tensorPow_pullback_translation_tensor_dual_iso_unit_monoidalV2.solution
end
namespace FermatProofs.S_AlgebraicGeometry_RiemannForm_nonempty_pullback_schemeNsmul_pullback_translation_iso


noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (n : ℕ) (Q : L.AlgPoints hc k) (hQ : n • Q = 0) :
    Nonempty ((Scheme.Modules.pullback (L.schemeNsmul n)).obj
        ((Scheme.Modules.pullback (translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))).obj 𝓛) ≅
      (Scheme.Modules.pullback (L.schemeNsmul n)).obj 𝓛) := by
  classical
  set y := RelativeGroupLaw.AlgPoints.toPoint Q with hydef
  let T := translation f L y
  let D := Scheme.Modules.dual 𝓛
  let Ny : A.Modules := (Scheme.Modules.pullback T).obj 𝓛 ⊗ D

  obtain ⟨hDinv, ⟨eD⟩⟩ := h𝓛.dual_monoidalV2
  let eD' : D ⊗ 𝓛 ≅ 𝟙_ A.Modules := β_ D 𝓛 ≪≫ eD

  have h1h := AlgebraicGeometry.Polarisation.inPicZero_pullback_translate_tensor_dual k f L hc hA 𝓛 h𝓛 (toUnitPt f y)
  have hNy : Scheme.Modules.IsInvertible Ny := h1h.1
  have hNy0 : ∀ x' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      Nonempty ((Scheme.Modules.pullback (L.translate x')).obj Ny ≅ Ny) := h1h.2
  obtain ⟨e2⟩ := AlgebraicGeometry.Scheme.Modules.nonempty_pullback_schemeNsmul_iso_tensorPow_of_forall_pullback_translate_iso_monoidalV2 k f L hc hA Ny hNy hNy0 n
  obtain ⟨e3⟩ := AlgebraicGeometry.RiemannForm.nonempty_tensorPow_pullback_translation_tensor_dual_iso_unit_monoidalV2 k f L hc hA 𝓛 h𝓛 n Q hQ

  refine ⟨?_⟩
  let Φ := Scheme.Modules.pullback (L.schemeNsmul n)
  calc Φ.obj ((Scheme.Modules.pullback T).obj 𝓛)
      ≅ Φ.obj ((Scheme.Modules.pullback T).obj 𝓛 ⊗ 𝟙_ A.Modules) := Φ.mapIso (ρ_ _).symm
    _ ≅ Φ.obj ((Scheme.Modules.pullback T).obj 𝓛 ⊗ (D ⊗ 𝓛)) := Φ.mapIso (whiskerLeftIso _ eD'.symm)
    _ ≅ Φ.obj (Ny ⊗ 𝓛) := Φ.mapIso (α_ _ _ _).symm
    _ ≅ Φ.obj Ny ⊗ Φ.obj 𝓛 := Scheme.Modules.pullbackTensorObjIso (L.schemeNsmul n) Ny 𝓛
    _ ≅ Ny.tensorPow n ⊗ Φ.obj 𝓛 := whiskerRightIso e2 _
    _ ≅ 𝟙_ A.Modules ⊗ Φ.obj 𝓛 := whiskerRightIso e3 _
    _ ≅ Φ.obj 𝓛 := λ_ _
end
end S_AlgebraicGeometry_RiemannForm_nonempty_pullback_schemeNsmul_pullback_translation_iso
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm

theorem AlgebraicGeometry.RiemannForm.nonempty_pullback_schemeNsmul_pullback_translation_iso
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (n : ℕ) (Q : L.AlgPoints hc k) (hQ : n • Q = 0) :
    Nonempty ((Scheme.Modules.pullback (L.schemeNsmul n)).obj
        ((Scheme.Modules.pullback (translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))).obj 𝓛) ≅
      (Scheme.Modules.pullback (L.schemeNsmul n)).obj 𝓛) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RiemannForm_nonempty_pullback_schemeNsmul_pullback_translation_iso.solution
end
