import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.IdealOfClosedSubscheme
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.PointOfTruncatedIdeal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.GeometricFibreSections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.UniformHilbertPolynomialBound
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.PointOfFlatSubscheme
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.GeometricFibreHilbertFunction
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_point_forall_mem_iff_of_isClosedImmersion_of_forall_geomFibreH0Finrank_eq_eval

p2m_open "MvPolynomial CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.HilbertFunctor"
attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m → ∀ (k : Type) [Field k] [IsAlgClosed k]
      (Z : Scheme.{0}) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)), IsClosedImmersion ι →
      ∀ (𝓛 : Z.Modules) (_h𝓛 : Scheme.Modules.IsInvertible 𝓛)
        (𝔓 : Scheme.Modules.ProjPresentation 𝓛 (ι ≫ ProjSpace.π k n) n) (_h𝔓 : 𝔓.toProj = ι),
      (∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
        ((Scheme.Modules.geomFibreH0Finrank (ι ≫ ProjSpace.π k n)
          (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules) (fun _ M => M ⊗ 𝓛) d) k (RingHom.id k) : ℕ) : ℚ) =
          P.eval (d : ℚ)) →
      ∃ q : Point k n (hilbertFunctionOf n P m),
        ∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
          (F ∈ q.I ↔ ∀ i : Fin (n + 1),
            ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0) := by
  classical
  obtain ⟨G, hG⟩ :=
    AlgebraicGeometry.HilbertFunctor.exists_forall_finrank_piece_eq_eval_of_isClosedImmersion_of_forall_mem_iff_of_eventually_eq n P
  refine ⟨G, ?_⟩
  intro m hm k _ _ Z ι hι 𝓛 h𝓛 𝔓 h𝔓 hh0
  obtain ⟨d₀, hd₀⟩ := hh0

  obtain ⟨I, hIhom, hIZ, P', D₁, hP'⟩ :=
    AlgebraicGeometry.HilbertFunctor.exists_ideal_forall_mem_iff_app_awayToSection_eq_zero_and_polynomial n k Z ι hι

  obtain ⟨q', hq'⟩ :=
    AlgebraicGeometry.HilbertFunctor.exists_point_hilbertFunctionOf_forall_mem_iff_of_forall_finrank_piece_eq n k P' D₁ I hIhom hP'

  have hZ' : ∀ d : ℕ, D₁ ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
      (F ∈ q'.I ↔ ∀ i : Fin (n + 1),
            ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0) :=
    fun d hd F hF => (hq' d hd F hF).trans (hIZ d F hF)

  obtain ⟨d₁, hd₁⟩ :=
    AlgebraicGeometry.HilbertFunctor.exists_forall_geomFibreH0Finrank_tensorPow_eq_hilbertFunctionOf_of_point
      n P' D₁ k q' Z ι hι hZ' 𝓛 h𝓛 𝔓 h𝔓

  have hev : ∃ D : ℕ, ∀ d : ℕ, D ≤ d → (Module.finrank k (piece I d) : ℚ) = P.eval (d : ℚ) := by
    refine ⟨max (max d₀ d₁) D₁, fun d hd => ?_⟩
    have hd0 : d₀ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
    have hd1 : d₁ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
    have hD1 : D₁ ≤ d := le_trans (le_max_right _ _) hd
    have h1 := hd₀ d hd0
    have h2 := hd₁ d hd1
    have h3 := hP' d hD1
    have h4 : hilbertFunctionOf n P' D₁ d = Module.finrank k (piece I d) := by
      have : ¬ d < D₁ := Nat.not_lt.mpr hD1
      simp only [hilbertFunctionOf, this, ite_false]
      rw [← h3, Int.floor_natCast]
      exact Int.toNat_natCast _
    have h5 : ((hilbertFunctionOf n P' D₁ d : ℕ) : ℚ) = P.eval (d : ℚ) := by
      rw [← h2]
      exact h1
    rw [← h5, h4]

  have hall := hG k Z ι hι I hIhom hIZ hev

  obtain ⟨q, hq⟩ :=
    AlgebraicGeometry.HilbertFunctor.exists_point_hilbertFunctionOf_forall_mem_iff_of_forall_finrank_piece_eq n k P m I hIhom
      (fun d hd => hall d (le_trans hm hd))
  exact ⟨q, fun d hd F hF => (hq d hd F hF).trans (hIZ d F hF)⟩
end S_AlgebraicGeometry_HilbertFunctor_exists_point_forall_mem_iff_of_isClosedImmersion_of_forall_geomFibreH0Finrank_eq_eval
end FermatProofs
section

open MvPolynomial CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry open AlgebraicGeometry.HilbertFunctor hiding exists_forall_finrank_piece_eq_eval_of_isClosedImmersion_of_forall_mem_iff_of_eventually_eq
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.HilbertFunctor.exists_point_forall_mem_iff_of_isClosedImmersion_of_forall_geomFibreH0Finrank_eq_eval
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m → ∀ (k : Type) [Field k] [IsAlgClosed k]
      (Z : Scheme.{0}) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)), IsClosedImmersion ι →
      ∀ (𝓛 : Z.Modules) (_h𝓛 : Scheme.Modules.IsInvertible 𝓛)
        (𝔓 : Scheme.Modules.ProjPresentation 𝓛 (ι ≫ ProjSpace.π k n) n) (_h𝔓 : 𝔓.toProj = ι),
      (∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
        ((Scheme.Modules.geomFibreH0Finrank (ι ≫ ProjSpace.π k n)
          (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules) (fun _ M => M ⊗ 𝓛) d) k (RingHom.id k) : ℕ) : ℚ) =
          P.eval (d : ℚ)) →
      ∃ q : Point k n (hilbertFunctionOf n P m),
        ∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
          (F ∈ q.I ↔ ∀ i : Fin (n + 1),
            ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_point_forall_mem_iff_of_isClosedImmersion_of_forall_geomFibreH0Finrank_eq_eval.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_point_forall_mem_iff_frame_toProj


open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor NeronModelInfra GoodReductionJacobian
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FramedHilbPoint

variable {A : Type} [CommRing A] {n : ℕ} {Z : Scheme.{0}}
  (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))

def Vanishes (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) : Prop :=
  ∀ i : Fin (n + 1),
    ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
      ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
        (HomogeneousLocalization.mk
          { deg := d
            num := ⟨F, hF⟩
            den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
            den_mem := ⟨d, rfl⟩ })) = 0

theorem vanishes_congr' {a b : ℕ} (e : a = b) {F G : MvPolynomial (Fin (n + 1)) A}
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A a)
    (hG : G ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A b) (h : F = G) :
    Vanishes ι a F hF ↔ Vanishes ι b G hG := by
  subst e; subst h; exact Iff.rfl

theorem vanishes_congr {d : ℕ} {F G : MvPolynomial (Fin (n + 1)) A} (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d)
    (hG : G ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) (h : F = G) :
    Vanishes ι d F hF ↔ Vanishes ι d G hG := by
  subst h; exact Iff.rfl

noncomputable abbrev frac (i : Fin (n + 1)) (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A)
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i) :=
  HomogeneousLocalization.mk
    { deg := d
      num := ⟨F, hF⟩
      den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
      den_mem := ⟨d, rfl⟩ }

theorem frac_zero (i : Fin (n + 1)) (d : ℕ) :
    frac i d (0 : MvPolynomial (Fin (n + 1)) A) (Submodule.zero_mem _) = 0 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero]
  exact Localization.mk_zero _

theorem frac_add (i : Fin (n + 1)) (d : ℕ) (F G : MvPolynomial (Fin (n + 1)) A)
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) (hG : G ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) :
    frac i d (F + G) (Submodule.add_mem _ hF hG) = frac i d F hF + frac i d G hG := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_mk]
  exact (Localization.add_mk_self _ _ _).symm

theorem frac_mul (i : Fin (n + 1)) (a b : ℕ) (H G : MvPolynomial (Fin (n + 1)) A)
    (hH : H ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A a) (hG : G ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A b) :
    frac i (a + b) (H * G) (SetLike.mul_mem_graded hH hG) = frac i a H hH * frac i b G hG := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_mk, Localization.mk_mul]
  congr 1
  exact Subtype.ext (pow_add _ _ _)

theorem vanishes_zero (d : ℕ) : Vanishes ι d 0 (Submodule.zero_mem _) := by
  intro i
  show ι.app _ (Proj.awayToSection _ (X i) (frac i d 0 (Submodule.zero_mem _))) = 0
  rw [frac_zero, map_zero, map_zero]

theorem vanishes_add {d : ℕ} {F G : MvPolynomial (Fin (n + 1)) A}
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) (hG : G ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d)
    (vF : Vanishes ι d F hF) (vG : Vanishes ι d G hG) : Vanishes ι d (F + G) (Submodule.add_mem _ hF hG) := by
  intro i
  show ι.app _ (Proj.awayToSection _ (X i) (frac i d (F + G) (Submodule.add_mem _ hF hG))) = 0
  rw [frac_add i d F G hF hG, map_add, map_add]
  have h1 := vF i
  have h2 := vG i
  change ι.app _ (Proj.awayToSection _ (X i) (frac i d F hF)) = 0 at h1
  change ι.app _ (Proj.awayToSection _ (X i) (frac i d G hG)) = 0 at h2
  rw [h1, h2, add_zero]

theorem vanishes_mul {a b : ℕ} {H G : MvPolynomial (Fin (n + 1)) A}
    (hH : H ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A a) (hG : G ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A b)
    (vG : Vanishes ι b G hG) : Vanishes ι (a + b) (H * G) (SetLike.mul_mem_graded hH hG) := by
  intro i
  show ι.app _ (Proj.awayToSection _ (X i) (frac i (a + b) (H * G) (SetLike.mul_mem_graded hH hG))) = 0
  rw [frac_mul i a b H G hH hG, map_mul, map_mul]
  have h2 := vG i
  change ι.app _ (Proj.awayToSection _ (X i) (frac i b G hG)) = 0 at h2
  rw [h2, mul_zero]

def AllVanish (f : MvPolynomial (Fin (n + 1)) A) : Prop :=
  ∀ d : ℕ, Vanishes ι d (homogeneousComponent d f) (homogeneousComponent_mem d f)

theorem allVanish_zero : AllVanish ι 0 := fun d => by
  rw [vanishes_congr ι _ (Submodule.zero_mem _) (map_zero _)]
  exact vanishes_zero ι d

theorem allVanish_add {f g : MvPolynomial (Fin (n + 1)) A} (hf : AllVanish ι f) (hg : AllVanish ι g) :
    AllVanish ι (f + g) := fun d => by
  rw [vanishes_congr ι _ (Submodule.add_mem _ (homogeneousComponent_mem d f) (homogeneousComponent_mem d g)) (map_add _ _ _)]
  exact vanishes_add ι _ _ (hf d) (hg d)

theorem allVanish_C_mul (c : A) {f : MvPolynomial (Fin (n + 1)) A} (hf : AllVanish ι f) : AllVanish ι (C c * f) := fun d => by
  have hC : C c ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A 0 := (mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ c)
  have hmem : C c * homogeneousComponent d f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d := by
    simpa using (SetLike.mul_mem_graded hC (homogeneousComponent_mem d f))
  rw [vanishes_congr ι _ hmem (homogeneousComponent_C_mul f d c)]
  have h := vanishes_mul ι hC (homogeneousComponent_mem d f) (hf d)
  exact (vanishes_congr' ι (Nat.zero_add d) _ hmem rfl).mp h

theorem allVanish_mul_X (k : Fin (n + 1)) {f : MvPolynomial (Fin (n + 1)) A} (hf : AllVanish ι f) : AllVanish ι (f * X k) := by
  intro d
  have hX : (X k : MvPolynomial (Fin (n + 1)) A) ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A 1 :=
    (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X A k)
  rw [mul_comm]
  cases d with
  | zero =>
    have h0 : homogeneousComponent 0 (X k * f) = 0 := by
      rw [homogeneousComponent_zero, coeff_X_mul', ite_eq_right (by simp), C_0]
    rw [vanishes_congr ι _ (Submodule.zero_mem _) h0]
    exact vanishes_zero ι 0
  | succ j =>
    have hdec : homogeneousComponent (1 + j) (X k * f) = X k * homogeneousComponent j f := by
      have := DirectSum.coe_decompose_mul_add_of_left_mem (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (b := f) (j := j) hX
      rw [← MvPolynomial.decomposition.decompose'_apply, ← MvPolynomial.decomposition.decompose'_apply]
      exact this
    have hmem : X k * homogeneousComponent j f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A (1 + j) :=
      SetLike.mul_mem_graded hX (homogeneousComponent_mem j f)
    have h := vanishes_mul ι hX (homogeneousComponent_mem j f) (hf j)
    have hdec' : homogeneousComponent (j + 1) (X k * f) = X k * homogeneousComponent j f := by
      rw [Nat.add_comm j 1]; exact hdec
    exact (vanishes_congr' ι (Nat.add_comm 1 j) hmem (homogeneousComponent_mem (j + 1) (X k * f)) hdec'.symm).mp h

theorem allVanish_mul (r : MvPolynomial (Fin (n + 1)) A) : ∀ (f : MvPolynomial (Fin (n + 1)) A), AllVanish ι f → AllVanish ι (r * f) := by
  refine @MvPolynomial.induction_on A (Fin (n + 1)) _
    (fun r => ∀ (f : MvPolynomial (Fin (n + 1)) A), AllVanish ι f → AllVanish ι (r * f)) r
    (fun c f hf => allVanish_C_mul ι c hf) (fun p q hp hq f hf => ?_) (fun p k hp f hf => ?_)
  · rw [add_mul]; exact allVanish_add ι (hp f hf) (hq f hf)
  · rw [mul_assoc]
    apply hp _
    rw [mul_comm]
    exact allVanish_mul_X ι k hf

theorem vanishes_of_mem_span (m d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d)
    (hmem : F ∈ Ideal.span { F : MvPolynomial (Fin (n + 1)) A | ∃ (d : ℕ) (hF : F.IsHomogeneous d), m ≤ d ∧
        Vanishes ι d F ((MvPolynomial.mem_homogeneousSubmodule d F).mpr hF) }) :
    Vanishes ι d F ((MvPolynomial.mem_homogeneousSubmodule d F).mpr hF) := by
  have hall : AllVanish ι F := by
    refine Submodule.span_induction (p := fun f _ => AllVanish ι f) ?_ (allVanish_zero ι) (fun _ _ _ _ h₁ h₂ => allVanish_add ι h₁ h₂)
      (fun r _ _ h => allVanish_mul ι r _ h) hmem
    rintro G ⟨dG, hG, -, vG⟩ d'
    have hc := homogeneousComponent_of_mem (m := d') ((MvPolynomial.mem_homogeneousSubmodule dG G).mpr hG)
    by_cases hdd : d' = dG
    · subst hdd
      rw [ite_eq_left rfl] at hc
      rw [vanishes_congr ι _ ((MvPolynomial.mem_homogeneousSubmodule _ G).mpr hG) hc]
      exact vG
    · rw [ite_eq_right hdd] at hc
      rw [vanishes_congr ι _ (Submodule.zero_mem _) hc]
      exact vanishes_zero ι d'
  have h := hall d
  have hc := homogeneousComponent_of_mem (m := d) ((MvPolynomial.mem_homogeneousSubmodule d F).mpr hF)
  rw [ite_eq_left rfl] at hc
  exact (vanishes_congr ι _ ((MvPolynomial.mem_homogeneousSubmodule d F).mpr hF) hc).mp h

end FramedHilbPoint

p2m_open "CategoryTheory.MonoidalCategory"

open FramedHilbPoint in
theorem solution
    (g N n : ℕ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (N + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) =
        (Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ g).eval (d : ℚ)) :
    ∃ D : ℕ, ∀ m : ℕ, D ≤ m → ∀ (R : Type) [CommRing R] (Xf : FramedPolarisedAbelianScheme g N n R),
      ∃ q : Point R N (hilbertFunctionOf N (Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ g) m), ∀ (d : ℕ), m ≤ d →
        ∀ (F : MvPolynomial (Fin (N + 1)) R) (hF : F.IsHomogeneous d),
          (F ∈ q.I ↔ ∀ i : Fin (N + 1),
            Xf.frame.toProj.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0) := by
  classical
  obtain ⟨D₀, h17⟩ :=
    AlgebraicGeometry.HilbertFunctor.exists_point_I_eq_span_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation N _ hP
  obtain ⟨D₂, hFD⟩ :=
    AlgebraicGeometry.HilbertFunctor.exists_point_forall_mem_iff_of_isClosedImmersion_of_forall_geomFibreH0Finrank_eq_eval N _ hP
  refine ⟨max D₀ D₂, fun m hm R _ Xf => ?_⟩
  have : Smooth Xf.f := Xf.bundle.smooth
  have hflat : Flat (Xf.frame.toProj ≫ ProjSpace.π R N) := by rw [Xf.frame.toProj_π]; infer_instance
  have hlfp : LocallyOfFinitePresentation (Xf.frame.toProj ≫ ProjSpace.π R N) := by rw [Xf.frame.toProj_π]; infer_instance
  obtain ⟨p, hp⟩ := h17 m (le_trans (le_max_left _ _) hm) R Xf.A Xf.frame.toProj Xf.frame_isClosedImmersion hflat hlfp (by
    intro k _ _ _ Zk ιk e hιk he hcomp
    obtain ⟨𝓛, 𝔓, h𝔓, hloc⟩ := AlgebraicGeometry.ProjSpace.exists_projPresentation_toProj_eq_and_locallyTrivial ιk
    have h𝓛 : Scheme.Modules.IsInvertible 𝓛 := ⟨hloc⟩
    refine hFD m (le_trans (le_max_right _ _) hm) k Zk ιk hιk 𝓛 h𝓛 𝔓 h𝔓 ⟨1, fun d hd => ?_⟩
    rw [AlgebraicGeometry.FramedPolarisedAbelianScheme.geomFibreH0Finrank_natRec_tensor_eq_of_realisation g N n R Xf k Zk ιk e hιk he hcomp 𝓛 h𝓛 𝔓 h𝔓 d hd]
    push_cast
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X])
  refine ⟨p, fun d hd F hF => ?_⟩
  constructor
  · intro hFI
    rw [hp] at hFI
    exact vanishes_of_mem_span Xf.frame.toProj m d F hF hFI
  · intro hv
    rw [hp]
    exact Ideal.subset_span ⟨d, hF, hd, hv⟩
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_point_forall_mem_iff_frame_toProj
end FermatProofs
section


open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor NeronModelInfra GoodReductionJacobian
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_point_forall_mem_iff_frame_toProj
    (g N n : ℕ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (N + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) =
        (Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ g).eval (d : ℚ)) :
    ∃ D : ℕ, ∀ m : ℕ, D ≤ m → ∀ (R : Type) [CommRing R] (Xf : FramedPolarisedAbelianScheme g N n R),
      ∃ q : Point R N (hilbertFunctionOf N (Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ g) m), ∀ (d : ℕ), m ≤ d →
        ∀ (F : MvPolynomial (Fin (N + 1)) R) (hF : F.IsHomogeneous d),
          (F ∈ q.I ↔ ∀ i : Fin (N + 1),
            Xf.frame.toProj.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_point_forall_mem_iff_frame_toProj.solution
end
