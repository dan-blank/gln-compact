import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.TwistingSheaf
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.MacaulayPowerStrictMono
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.GotzmannPersistence
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.IdealSheafOfHomogeneousIdeal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.IdealSheafEqKernel
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.PointOfProjectivePieces
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.UniformHilbertPolynomialBound
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ClosedSubschemeFinitePresentation
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_app_awayToSection_linearForm_mul_eq_zero_imp_of_forall_mul_mem_imp

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable def awayMk {n : ℕ} (k : Type) [Field k] (i : Fin (n + 1)) (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k)
    (hF : F.IsHomogeneous d) :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i) :=
  HomogeneousLocalization.mk
    { deg := d
      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
      den_mem := ⟨d, rfl⟩ }

theorem val_awayMk {n : ℕ} (k : Type) [Field k] (i : Fin (n + 1)) (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k)
    (hF : F.IsHomogeneous d) :
    (awayMk k i d F hF).val = Localization.mk F (⟨MvPolynomial.X i ^ d, ⟨d, rfl⟩⟩ : Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) k)) := by
  rw [awayMk, HomogeneousLocalization.val_mk]

theorem awayMk_mul {n : ℕ} (k : Type) [Field k] (i : Fin (n + 1)) (d d' : ℕ) (F F' : MvPolynomial (Fin (n + 1)) k)
    (hF : F.IsHomogeneous d) (hF' : F'.IsHomogeneous d') :
    awayMk k i d F hF * awayMk k i d' F' hF' = awayMk k i (d + d') (F * F') (hF.mul hF') := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, val_awayMk, val_awayMk, val_awayMk, Localization.mk_mul, Localization.mk_eq_mk_iff]
  exact Localization.r_of_eq (by simp only [Submonoid.coe_mul]; ring)

theorem awayMk_X_pow_mul {n : ℕ} (k : Type) [Field k] (i : Fin (n + 1)) (N d : ℕ) (F : MvPolynomial (Fin (n + 1)) k)
    (hF : F.IsHomogeneous d) :
    awayMk k i (N + d) (MvPolynomial.X i ^ N * F) ((MvPolynomial.isHomogeneous_X_pow i N).mul hF) = awayMk k i d F hF := by
  apply HomogeneousLocalization.val_injective
  rw [val_awayMk, val_awayMk, Localization.mk_eq_mk_iff]
  exact Localization.r_of_eq (by simp only; ring)

theorem _root_.AlgebraicGeometry.ProjSpace.app_awayToSection_linearForm_mul_eq_zero_imp_of_forall_mul_mem_imp
    (n m : ℕ) (k : Type) [Field k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (hZ : (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)))
    (a : Fin (n + 1) → k)
    (hnzd : ∀ e : ℕ, m ≤ e → ∀ f : MvPolynomial (Fin (n + 1)) k, f.IsHomogeneous e →
      (∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j) * f ∈ J → f ∈ J) :
    ∀ (i : Fin (n + 1)) (t : Γ(Zk, ιk ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))),
        (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
            (HomogeneousLocalization.mk
              { deg := 1
                num := ⟨(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j), (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
                  (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X (a j) j)⟩
                den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow i 1)⟩
                den_mem := ⟨1, rfl⟩ }))) * t = 0 → t = 0 := by
  classical
  intro i t ht
  set 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k with h𝒜
  have hXi : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) k) ∈ 𝒜 1 := ProjSpace.X_mem_one k n i
  have isAffineOpen_coverInter : IsAffineOpen (Proj.basicOpen 𝒜 (MvPolynomial.X i)) := Proj.isAffineOpen_basicOpen 𝒜 (MvPolynomial.X i) hXi one_pos
  set ℓ : MvPolynomial (Fin (n + 1)) k := ∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j with hℓ
  have hℓhom : ℓ.IsHomogeneous 1 := by
    rw [hℓ]; exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X (a j) j

  have hZ' : ∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
      (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen 𝒜 (MvPolynomial.X i))) (Proj.awayToSection 𝒜 (MvPolynomial.X i) (awayMk k i d F hF)) = 0) :=
    hZ
  have ht' : (ιk.app (Proj.basicOpen 𝒜 (MvPolynomial.X i))) (Proj.awayToSection 𝒜 (MvPolynomial.X i) (awayMk k i 1 ℓ hℓhom)) * t = 0 := ht
  clear hZ ht

  obtain ⟨s, rfl⟩ := ιk.app_surjective (Proj.basicOpen 𝒜 (MvPolynomial.X i)) isAffineOpen_coverInter t
  obtain ⟨z, rfl⟩ : ∃ z, Proj.awayToSection 𝒜 (MvPolynomial.X i) z = s := by
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X i) hXi one_pos).hom).2 s
    exact ⟨z, hz⟩
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective z
  obtain ⟨j, hj⟩ := c.den_mem
  have hj' : MvPolynomial.X i ^ j = (c.den : MvPolynomial (Fin (n + 1)) k) := hj
  have hdeg : j = c.deg :=
    DirectSum.degree_eq_of_mem_mem 𝒜 ((MvPolynomial.mem_homogeneousSubmodule j _).2 (MvPolynomial.isHomogeneous_X_pow i j))
      (hj' ▸ c.den.2) (pow_ne_zero j (MvPolynomial.X_ne_zero i))
  subst hdeg
  have hHe : (c.num : MvPolynomial (Fin (n + 1)) k).IsHomogeneous c.deg := (MvPolynomial.mem_homogeneousSubmodule c.deg _).1 c.num.2
  have ez : HomogeneousLocalization.mk c = awayMk k i c.deg (c.num : MvPolynomial (Fin (n + 1)) k) hHe := by
    apply HomogeneousLocalization.val_injective
    rw [val_awayMk, HomogeneousLocalization.val_mk]
    congr 1
    exact Subtype.ext hj'.symm
  rw [ez] at ht' ⊢

  rw [← map_mul, ← map_mul, awayMk_mul] at ht'
  have hmem : Proj.awayToSection 𝒜 (MvPolynomial.X i) (awayMk k i (1 + c.deg) (ℓ * (c.num : MvPolynomial (Fin (n + 1)) k)) (hℓhom.mul hHe)) ∈
      ιk.ker.ideal ⟨Proj.basicOpen 𝒜 (MvPolynomial.X i), isAffineOpen_coverInter⟩ := by
    rw [Scheme.Hom.ker_apply]
    exact ht'

  obtain ⟨N, hNm, hN⟩ := AlgebraicGeometry.ProjSpace.exists_forall_awayToSection_mk_X_pow_mul_mem_ideal_of_mem_ideal n k ιk.ker i (1 + c.deg)
    (ℓ * (c.num : MvPolynomial (Fin (n + 1)) k)) (hℓhom.mul hHe) hmem m

  have hJ1 : MvPolynomial.X i ^ N * (ℓ * (c.num : MvPolynomial (Fin (n + 1)) k)) ∈ J := by
    refine (hZ' (N + (1 + c.deg)) (by omega) _ ((MvPolynomial.isHomogeneous_X_pow i N).mul (hℓhom.mul hHe))).2 fun j' => ?_
    have := hN j'
    rw [Scheme.Hom.ker_apply] at this
    exact this

  have hJ2 : MvPolynomial.X i ^ N * (c.num : MvPolynomial (Fin (n + 1)) k) ∈ J := by
    apply hnzd (N + c.deg) (by omega) _ ((MvPolynomial.isHomogeneous_X_pow i N).mul hHe)
    have : ℓ * (MvPolynomial.X i ^ N * (c.num : MvPolynomial (Fin (n + 1)) k)) = MvPolynomial.X i ^ N * (ℓ * (c.num : MvPolynomial (Fin (n + 1)) k)) := by ring
    rw [this]; exact hJ1

  have h0 := (hZ' (N + c.deg) (by omega) _ ((MvPolynomial.isHomogeneous_X_pow i N).mul hHe)).1 hJ2 i
  rw [awayMk_X_pow_mul] at h0
  exact h0
end S_AlgebraicGeometry_ProjSpace_app_awayToSection_linearForm_mul_eq_zero_imp_of_forall_mul_mem_imp
end FermatProofs
end
section
namespace FermatProofs.S_MvPolynomial_finrank_piece_span_sup_linearForm_eq_macaulayPow_and_lt

set_option autoImplicit false

open MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

theorem _root_.MvPolynomial.finrank_piece_span_sup_linearForm_eq_macaulayPow_and_lt
    (n m : ℕ) (hm : 1 ≤ m) (k : Type) [Field k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) k), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (a : Fin (n + 1) → k)
    (hgrowth : Module.finrank k (piece (J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)}) (m + 1)) =
      Nat.macaulayPow m (Module.finrank k (piece (J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)}) m)))
    (hsum : Nat.macaulayPow m (Module.finrank k (piece (J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)}) m)) +
        Module.finrank k (piece J m) = Nat.macaulayPow m (Module.finrank k (piece J m))) :
    let J' : Ideal (MvPolynomial (Fin (n + 1)) k) :=
      Ideal.span {f | f ∈ J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧ f.IsHomogeneous m}
    Module.finrank k (piece J' (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J' m)) ∧
    (0 < Module.finrank k (piece J m) → Module.finrank k (piece J' m) < Module.finrank k (piece J m)) := by
  classical
  intro J'
  set ℓ : MvPolynomial (Fin (n + 1)) k := ∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j with hℓ
  have hℓhom : ℓ.IsHomogeneous 1 := by
    rw [hℓ]; exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X (a j) j

  obtain ⟨s, hs, rfl⟩ := hJ
  have hJle : Ideal.span s ≤ J' := by
    refine Ideal.span_le.2 fun t ht => Ideal.subset_span ⟨?_, hs t ht⟩
    exact Ideal.mem_sup_left (Ideal.subset_span ht)
  have hJ'le : J' ≤ Ideal.span s ⊔ Ideal.span {ℓ} := Ideal.span_le.2 fun f hf => hf.1

  have hJ'hom : J'.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
    Ideal.homogeneous_span _ _ fun f hf => ⟨m, (MvPolynomial.mem_homogeneousSubmodule m f).2 hf.2⟩
  have hJ'comp : ∀ f ∈ J', ∀ i : ℕ, MvPolynomial.homogeneousComponent i f ∈ J' := by
    intro f hf i
    have := hJ'hom i hf
    rwa [← MvPolynomial.decomposition.decompose'_apply]

  have hmonoℓ : ∀ (c : MvPolynomial (Fin (n + 1)) k), c.IsHomogeneous m → c * ℓ ∈ J' := by
    intro c hc
    rw [c.as_sum, Finset.sum_mul]
    refine Ideal.sum_mem _ fun d hd => ?_
    have hdeg : d.degree = m := by
      rw [Finsupp.degree_eq_weight_one]; exact hc (MvPolynomial.mem_support_iff.1 hd)
    have hd0 : d ≠ 0 := fun h0 => by rw [h0, map_zero] at hdeg; omega
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd0
    have hi' : 1 ≤ d i := Nat.one_le_iff_ne_zero.2 (by simpa using hi)
    have hsplit : d = Finsupp.single i 1 + (d - Finsupp.single i 1) := by
      ext j
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    have hdeg' : (d - Finsupp.single i 1).degree + 1 = m := by
      have := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single] at this
      omega
    have hprod : (d.prod fun j e => (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) k) ^ e) =
        MvPolynomial.X i * (d - Finsupp.single i 1).prod fun j e => (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) k) ^ e := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]), Finsupp.prod_single_index (by simp), pow_one]
    have hrest : (((d - Finsupp.single i 1).prod fun j e => (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) k) ^ e) * ℓ) ∈ J' := by
      refine Ideal.subset_span ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton'.2 ⟨_, rfl⟩), ?_⟩
      have hmono : ((d - Finsupp.single i 1).prod fun j e => (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) k) ^ e).IsHomogeneous (m - 1) := by
        have e1 : MvPolynomial.monomial (d - Finsupp.single i 1) (1 : k) =
            (d - Finsupp.single i 1).prod fun j e => (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) k) ^ e := by
          rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
        rw [← e1]
        exact MvPolynomial.isHomogeneous_monomial _ (by omega)
      have := hmono.mul hℓhom
      rwa [Nat.sub_add_cancel hm] at this
    rw [MvPolynomial.monomial_eq, hprod]
    have e2 : MvPolynomial.C (MvPolynomial.coeff d c) * ((MvPolynomial.X i) * ((d - Finsupp.single i 1).prod fun j e =>
        (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) k) ^ e)) * ℓ =
        (MvPolynomial.C (MvPolynomial.coeff d c) * MvPolynomial.X i) *
          ((((d - Finsupp.single i 1).prod fun j e => (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) k) ^ e)) * ℓ) := by ring
    rw [e2]
    exact Ideal.mul_mem_left _ _ hrest

  have hcomp : ∀ c : MvPolynomial (Fin (n + 1)) k,
      MvPolynomial.homogeneousComponent (m + 1) (c * ℓ) = MvPolynomial.homogeneousComponent m c * ℓ := by
    intro c
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent c, Finset.sum_mul]
    rw [map_sum]
    have hterm : ∀ e : ℕ, MvPolynomial.homogeneousComponent (m + 1) (MvPolynomial.homogeneousComponent e c * ℓ) =
        if e = m then MvPolynomial.homogeneousComponent m c * ℓ else 0 := by
      intro e
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule _ _).2 ((MvPolynomial.homogeneousComponent_isHomogeneous e c).mul hℓhom))]
      by_cases he : e = m
      · subst he; simp
      · rw [ite_eq_right (by omega), ite_eq_right he]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hlt
    · rfl
    · rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega), zero_mul]

  have hm1 : ∀ F : MvPolynomial (Fin (n + 1)) k, F.IsHomogeneous (m + 1) → F ∈ Ideal.span s ⊔ Ideal.span {ℓ} → F ∈ J' := by
    intro F hF hmem
    obtain ⟨j, hj, r, hr, rfl⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    have e := MvPolynomial.homogeneousComponent_of_mem (m := m + 1) ((MvPolynomial.mem_homogeneousSubmodule (m + 1) _).2 hF)
    rw [ite_eq_left rfl] at e
    rw [← e, map_add, hcomp]
    exact Ideal.add_mem _ (hJ'comp j (hJle hj) (m + 1)) (hmonoℓ _ (MvPolynomial.homogeneousComponent_isHomogeneous m c))

  have exists_opens_agree_mem : ∀ d, (∀ F : MvPolynomial (Fin (n + 1)) k, F.IsHomogeneous d → (F ∈ J' ↔ F ∈ Ideal.span s ⊔ Ideal.span {ℓ})) →
      Module.finrank k (piece J' d) = Module.finrank k (piece (Ideal.span s ⊔ Ideal.span {ℓ}) d) := by
    intro d h
    apply LinearEquiv.finrank_eq
    apply Submodule.quotEquivOfEq
    ext ⟨F, hF⟩
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.restrictScalars_mem]
    exact h F ((MvPolynomial.mem_homogeneousSubmodule d F).1 hF)
  have hm_iff : ∀ F : MvPolynomial (Fin (n + 1)) k, F.IsHomogeneous m → (F ∈ J' ↔ F ∈ Ideal.span s ⊔ Ideal.span {ℓ}) :=
    fun F hF => ⟨fun h => hJ'le h, fun h => Ideal.subset_span ⟨h, hF⟩⟩
  have hm1_iff : ∀ F : MvPolynomial (Fin (n + 1)) k, F.IsHomogeneous (m + 1) → (F ∈ J' ↔ F ∈ Ideal.span s ⊔ Ideal.span {ℓ}) :=
    fun F hF => ⟨fun h => hJ'le h, fun h => hm1 F hF h⟩
  have hfm := exists_opens_agree_mem m hm_iff
  have hfm1 := exists_opens_agree_mem (m + 1) hm1_iff
  refine ⟨by rw [hfm, hfm1]; exact hgrowth, fun hpos => ?_⟩
  rw [hfm]
  by_contra hge
  push Not at hge
  have hmono : Nat.macaulayPow m (Module.finrank k (piece (Ideal.span s) m)) ≤
      Nat.macaulayPow m (Module.finrank k (piece (Ideal.span s ⊔ Ideal.span {ℓ}) m)) := by
    rcases hge.eq_or_lt with h | h
    · rw [h]
    · exact (Nat.macaulayPow_lt_macaulayPow_of_lt hm h).le
  omega
end S_MvPolynomial_finrank_piece_span_sup_linearForm_eq_macaulayPow_and_lt
end FermatProofs
end
section
namespace FermatProofs.S_MvPolynomial_mem_of_forall_exists_X_pow_mul_mem_of_finrank_piece_succ_eq_macaulayPow

set_option autoImplicit false

open MvPolynomial AlgebraicGeometry.HilbertFunctor

namespace HomogeneousIdealSaturation

variable (n : ℕ)

attribute [local simp] FermatProofs.S_Finsupp_card_le_macaulayPow_card_of_forall_sub_single_mem.MacaulayClementsLindstromBound.mem_Mon

attribute [local simp] FermatProofs.S_MvPolynomial_exists_span_monomial_finrank_piece_eq_and_finrank_piece_succ_eq_macaulayPow.LexGrowth.var_apply

attribute [local simp] FermatProofs.S_MvPolynomial_exists_span_monomial_finrank_piece_eq_and_finrank_piece_succ_eq_macaulayPow.LexGrowth.degree_var

open FermatProofs.S_MvPolynomial_exists_span_monomial_finrank_piece_eq_and_finrank_piece_succ_eq_macaulayPow.LexGrowth (shift)
theorem shift_mono (j : ℕ) {B B' : Finset (Fin (n + 1) →₀ ℕ)} (hB : B ⊆ B') :
    shift n j B ⊆ shift n j B' := by
  unfold shift; split_ifs
  · exact Finset.map_subset_map.mpr hB
  · exact Finset.Subset.refl _

open FermatProofs.S_MvPolynomial_exists_forall_eval_ne_zero_macaulayPow_finrank_piece_sup_add_le.GreenHyperplaneRestriction (macaulayPow_one)
open FermatProofs.S_Nat_exists_forall_eq_macaulayPow_of_forall_le_macaulayPow.GotzNum (choose_top_le le_top_of_choose_le lt_choose_top_succ macaulayPow_lt_choose macaulayPow_succ rem rem_add_choose top)
theorem macaulayPow_lt_succ : ∀ (d a : ℕ), Nat.macaulayPow (d + 1) a < Nat.macaulayPow (d + 1) (a + 1)
  | 0, a => by
      rw [macaulayPow_one, macaulayPow_one]
      have h2 : (a + 1 + 1).choose 2 = (a + 1) + (a + 1).choose 2 := by
        have h := Nat.choose_succ_succ' (a + 1) 1
        rw [Nat.choose_one_right] at h
        exact h
      omega
  | d + 1, a => by
      have hT : top (d + 1) a ≤ top (d + 1) (a + 1) :=
        le_top_of_choose_le _ _ _ ((choose_top_le (d + 1) a).trans (Nat.le_succ a))
      rcases hT.eq_or_lt with hT | hT
      · rw [macaulayPow_succ (d + 1) a, macaulayPow_succ (d + 1) (a + 1), hT]
        have hr : rem (d + 1) (a + 1) = rem (d + 1) a + 1 := by
          have h1 := rem_add_choose (d + 1) a
          have h2 := rem_add_choose (d + 1) (a + 1)
          rw [hT] at h1
          omega
        rw [hr]
        have := macaulayPow_lt_succ d (rem (d + 1) a)
        omega
      · have h1 : Nat.macaulayPow (d + 1 + 1) a < (top (d + 1) a + 1 + 1).choose (d + 1 + 1 + 1) :=
          macaulayPow_lt_choose (d + 1 + 1) (top (d + 1) a + 1) a (lt_choose_top_succ (d + 1) a)
        have h2 : (top (d + 1) a + 1 + 1).choose (d + 1 + 1 + 1) ≤
            (top (d + 1) (a + 1) + 1).choose (d + 1 + 1 + 1) := Nat.choose_le_choose _ (by omega)
        have h3 : (top (d + 1) (a + 1) + 1).choose (d + 1 + 1 + 1) ≤ Nat.macaulayPow (d + 1 + 1) (a + 1) := by
          rw [macaulayPow_succ]; exact Nat.le_add_right _ _
        omega

section Sat

variable (K : Type) [Field K]

local notation "𝒮" => MvPolynomial (Fin (n + 1)) K
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K

attribute [local instance] MvPolynomial.gradedAlgebra

theorem hc_eq (p : MvPolynomial (Fin (n + 1)) K) (k : ℕ) :
    homogeneousComponent k p = (DirectSum.decompose 𝒜 p k : MvPolynomial (Fin (n + 1)) K) := by
  rw [← DirectSum.Decomposition.decompose'_eq, MvPolynomial.decomposition.decompose'_apply]

theorem hc_mul_left {a b : MvPolynomial (Fin (n + 1)) K} {i : ℕ} (ha : a.IsHomogeneous i) (j : ℕ) :
    homogeneousComponent (i + j) (a * b) = a * homogeneousComponent j b := by
  rw [hc_eq, hc_eq]
  exact DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (b := b) ((mem_homogeneousSubmodule i a).2 ha)

theorem hc_mul_right {a b : MvPolynomial (Fin (n + 1)) K} {j : ℕ} (hb : b.IsHomogeneous j) (e : ℕ) :
    homogeneousComponent e (a * b) = if j ≤ e then homogeneousComponent (e - j) a * b else 0 := by
  classical
  rw [hc_eq, hc_eq]
  convert DirectSum.coe_decompose_mul_of_right_mem 𝒜 (a := a) e ((mem_homogeneousSubmodule j b).2 hb) using 2

noncomputable def sat (J : Ideal (MvPolynomial (Fin (n + 1)) K)) : Ideal (MvPolynomial (Fin (n + 1)) K) where
  carrier := {G | ∀ i : Fin (n + 1), ∃ N : ℕ, X i ^ N * G ∈ J}
  zero_mem' := fun i => ⟨0, by rw [mul_zero]; exact J.zero_mem⟩
  add_mem' := fun {a b} ha hb i => by
    obtain ⟨N, hN⟩ := ha i
    obtain ⟨M, hM⟩ := hb i
    refine ⟨N + M, ?_⟩
    rw [mul_add]
    refine J.add_mem ?_ ?_
    · rw [pow_add, mul_comm (X i ^ N), mul_assoc]; exact J.mul_mem_left _ hN
    · rw [pow_add, mul_assoc]; exact J.mul_mem_left _ hM
  smul_mem' := fun c {a} ha i => by
    obtain ⟨N, hN⟩ := ha i
    exact ⟨N, by rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left _ hN⟩

theorem mem_sat {J : Ideal (MvPolynomial (Fin (n + 1)) K)} {G : MvPolynomial (Fin (n + 1)) K} :
    G ∈ sat n K J ↔ ∀ i : Fin (n + 1), ∃ N : ℕ, X i ^ N * G ∈ J := Iff.rfl

theorem le_sat (J : Ideal (MvPolynomial (Fin (n + 1)) K)) : J ≤ sat n K J :=
  fun G hG i => ⟨0, by rw [pow_zero, one_mul]; exact hG⟩

theorem pow_mul_mem_of_le {J : Ideal (MvPolynomial (Fin (n + 1)) K)} {G : MvPolynomial (Fin (n + 1)) K}
    {i : Fin (n + 1)} {N M : ℕ} (h : X i ^ N * G ∈ J) (hNM : N ≤ M) : X i ^ M * G ∈ J := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [pow_add, mul_comm (X i ^ N), mul_assoc]
  exact J.mul_mem_left _ h

theorem sat_homogeneous {J : Ideal (MvPolynomial (Fin (n + 1)) K)}
    (hJh : ∀ p ∈ J, ∀ k : ℕ, homogeneousComponent k p ∈ J) :
    ∀ p ∈ sat n K J, ∀ k : ℕ, homogeneousComponent k p ∈ sat n K J := by
  intro p hp k i
  obtain ⟨N, hN⟩ := hp i
  refine ⟨N, ?_⟩
  rw [← hc_mul_left n K (isHomogeneous_X_pow i N)]
  exact hJh _ hN _

open FermatProofs.S_MvPolynomial_finrank_piece_succ_le_macaulayPow.MacaulayRed (W finite_homogeneousSubmodule)
theorem finrank_piece_add (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : ℕ) :
    Module.finrank K (piece I e) + Module.finrank K (W n K I e) = Module.finrank K ↥(𝒜 e) := by
  have := finite_homogeneousSubmodule n K e
  exact Submodule.finrank_quotient_add_finrank _

theorem finrank_piece_le_of_le {I I' : Ideal (MvPolynomial (Fin (n + 1)) K)} (h : I ≤ I') (e : ℕ) :
    Module.finrank K (piece I' e) ≤ Module.finrank K (piece I e) :=
  _root_.FermatProofs.S_MvPolynomial_exists_forall_sum_C_mul_X_mul_mem_imp_of_forall_exists_X_pow_mul_mem.GenericLinearNonzeroDivisor.finrank_piece_le_of_le n K h e

theorem idealDegreePart_eq_of_le_of_finrank_eq {I I' : Ideal (MvPolynomial (Fin (n + 1)) K)} (h : I ≤ I') (e : ℕ)
    (he : Module.finrank K (piece I' e) = Module.finrank K (piece I e)) :
    W n K I e = W n K I' e :=
  _root_.FermatProofs.S_MvPolynomial_exists_forall_sum_C_mul_X_mul_mem_imp_of_forall_exists_X_pow_mul_mem.GenericLinearNonzeroDivisor.idealDegreePart_eq_of_le_of_finrank_eq n K h e he

theorem exists_le_of_degree_ge (N : ℕ) (μ : Fin (n + 1) →₀ ℕ) (h : (n + 1) * N ≤ μ.degree) :
    ∃ i : Fin (n + 1), N ≤ μ i := by
  by_contra hcon
  push Not at hcon
  have hN : 0 < N := by have := hcon 0; omega
  have hsum : μ.degree ≤ (n + 1) * (N - 1) := by
    rw [Finsupp.degree_eq_sum]
    calc ∑ i, μ i ≤ ∑ _i : Fin (n + 1), (N - 1) := Finset.sum_le_sum fun i _ => by have := hcon i; omega
      _ = (n + 1) * (N - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have : (n + 1) * N ≤ (n + 1) * (N - 1) := h.trans hsum
  have := Nat.le_of_mul_le_mul_left this (by omega)
  omega

open FermatProofs.S_MvPolynomial_finrank_piece_succ_le_macaulayPow.MacaulayRed (degree_eq_of_mem_support)
theorem mul_mem_of_saturated {J : Ideal (MvPolynomial (Fin (n + 1)) K)} (N : ℕ)
    (q : MvPolynomial (Fin (n + 1)) K) (hq : ∀ i : Fin (n + 1), X i ^ N * q ∈ J)
    {k : ℕ} (a : MvPolynomial (Fin (n + 1)) K) (ha : a.IsHomogeneous k) (hk : (n + 1) * N ≤ k) :
    a * q ∈ J := by
  classical
  rw [a.as_sum, Finset.sum_mul]
  refine J.sum_mem fun μ hμ => ?_
  have hdeg : μ.degree = k := degree_eq_of_mem_support n K ha hμ
  obtain ⟨i, hi⟩ := exists_le_of_degree_ge n N μ (hdeg ▸ hk)
  have hμ' : μ = (μ - Finsupp.single i N) + Finsupp.single i N := by
    rw [tsub_add_cancel_of_le]
    exact Finsupp.single_le_iff.2 (by simpa using hi)
  rw [hμ', monomial_add_single, mul_assoc]
  exact J.mul_mem_left _ (hq i)

theorem hc_mul_mem {J : Ideal (MvPolynomial (Fin (n + 1)) K)} (N D : ℕ)
    (t : MvPolynomial (Fin (n + 1)) K) (ht : ∀ (j : ℕ) (i : Fin (n + 1)), X i ^ N * homogeneousComponent j t ∈ J)
    (hD : t.totalDegree ≤ D) (a : MvPolynomial (Fin (n + 1)) K) (e : ℕ) (he : (n + 1) * N + D ≤ e) :
    homogeneousComponent e (a * t) ∈ J := by
  classical
  have hat : a * t = a * ∑ j ∈ Finset.range (t.totalDegree + 1), homogeneousComponent j t := by
    rw [sum_homogeneousComponent]
  rw [hat, Finset.mul_sum, map_sum]
  refine J.sum_mem fun j hj => ?_
  rw [hc_mul_right n K (homogeneousComponent_isHomogeneous j t)]
  split_ifs with hje
  · have hj' : j ≤ D := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hD
    exact mul_mem_of_saturated n K N _ (ht j) _ (homogeneousComponent_isHomogeneous (e - j) a) (by omega)
  · exact J.zero_mem

theorem eventually_mem {J : Ideal (MvPolynomial (Fin (n + 1)) K)}
    (hJh : ∀ p ∈ J, ∀ k : ℕ, homogeneousComponent k p ∈ J) :
    ∃ E : ℕ, ∀ e : ℕ, E ≤ e → ∀ G : MvPolynomial (Fin (n + 1)) K, G.IsHomogeneous e → G ∈ sat n K J → G ∈ J := by
  classical

  obtain ⟨T, hT⟩ := (inferInstance : IsNoetherianRing (MvPolynomial (Fin (n + 1)) K)).noetherian (sat n K J)

  let Nf : MvPolynomial (Fin (n + 1)) K → Fin (n + 1) → ℕ := fun t i =>
    if h : t ∈ sat n K J then (h i).choose else 0
  let N : ℕ := T.sup fun t => Finset.univ.sup fun i => Nf t i
  let D : ℕ := T.sup fun t => t.totalDegree
  have hTsat : ∀ t ∈ T, t ∈ sat n K J := fun t ht => by rw [← hT]; exact Submodule.subset_span ht
  have hN : ∀ t ∈ T, ∀ i, X i ^ N * t ∈ J := by
    intro t ht i
    have h1 : Nf t i ≤ N := (Finset.le_sup (f := fun i => Nf t i) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun t => Finset.univ.sup fun i => Nf t i) ht)
    have h2 : X i ^ Nf t i * t ∈ J := by
      simp only [Nf, dite_eq_left (hTsat t ht)]
      exact ((hTsat t ht) i).choose_spec
    exact pow_mul_mem_of_le n K h2 h1
  have hNc : ∀ t ∈ T, ∀ (j : ℕ) (i : Fin (n + 1)), X i ^ N * homogeneousComponent j t ∈ J := by
    intro t ht j i
    rw [← hc_mul_left n K (isHomogeneous_X_pow i N)]
    exact hJh _ (hN t ht i) _
  refine ⟨(n + 1) * N + D, fun e he G hG hGs => ?_⟩
  rw [← hT] at hGs
  obtain ⟨r, f, g, hsum⟩ := Submodule.mem_span_set'.1 hGs
  have hGe : homogeneousComponent e G = G := by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule e G).2 hG), ite_eq_left rfl]
  rw [← hGe, ← hsum, map_sum]
  refine J.sum_mem fun j _ => ?_
  rw [smul_eq_mul]
  exact hc_mul_mem n K N D (g j : MvPolynomial (Fin (n + 1)) K) (hNc _ (g j).2)
    (Finset.le_sup (f := fun t => t.totalDegree) (g j).2) (f j) e he

end Sat

end HomogeneousIdealSaturation
p2m_reactivate "FermatProofs.S_MvPolynomial_mem_of_forall_exists_X_pow_mul_mem_of_finrank_piece_succ_eq_macaulayPow.HomogeneousIdealSaturation"

open FermatProofs.S_MvPolynomial_finrank_piece_succ_le_macaulayPow.MacaulayRed (W finite_homogeneousSubmodule)
open FermatProofs.S_MvPolynomial_forall_finrank_piece_succ_eq_macaulayPow_of_finrank_piece_succ_eq_macaulayPow.MaximalGrowthPersistence (homogeneousComponent_mem_of_span)
open FermatProofs.S_Nat_macaulayPow_add_add_le_macaulayPow_add_of_le_add.GreenNum (macaulayPow_strictMono)
open HomogeneousIdealSaturation in

theorem _root_.MvPolynomial.mem_of_forall_exists_X_pow_mul_mem_of_finrank_piece_succ_eq_macaulayPow
    (n m : ℕ) (hm : 1 ≤ m) (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank K (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank K (piece J m)))
    (d : ℕ) (hd : m ≤ d) (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d)
    (hsat : ∀ i : Fin (n + 1), ∃ N : ℕ, X i ^ N * F ∈ J) :
    F ∈ J := by
  classical
  have hJh := homogeneousComponent_mem_of_span n K m J hJ
  have hpers := MvPolynomial.forall_finrank_piece_succ_eq_macaulayPow_of_finrank_piece_succ_eq_macaulayPow
    n m hm K J hJ hmax
  have hJ'h := sat_homogeneous n K hJh
  have hle := le_sat n K J

  have step : ∀ e, m ≤ e → Module.finrank K (piece (sat n K J) e) < Module.finrank K (piece J e) →
      Module.finrank K (piece (sat n K J) (e + 1)) < Module.finrank K (piece J (e + 1)) := by
    intro e he hlt
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    calc Module.finrank K (piece (sat n K J) (e' + 1 + 1))
        ≤ Nat.macaulayPow (e' + 1) (Module.finrank K (piece (sat n K J) (e' + 1))) :=
          MvPolynomial.finrank_piece_succ_le_macaulayPow n (e' + 1) (by omega) K (sat n K J) hJ'h
      _ < Nat.macaulayPow (e' + 1) (Module.finrank K (piece J (e' + 1))) := macaulayPow_strictMono e' hlt
      _ = Module.finrank K (piece J (e' + 1 + 1)) := (hpers (e' + 1) he).symm
  have prop : ∀ k : ℕ, Module.finrank K (piece (sat n K J) d) < Module.finrank K (piece J d) →
      Module.finrank K (piece (sat n K J) (d + k)) < Module.finrank K (piece J (d + k)) := by
    intro k hlt
    induction k with
    | zero => exact hlt
    | succ k ih => exact step (d + k) (by omega) ih
  obtain ⟨E, hE⟩ := eventually_mem n K hJh
  have heq : Module.finrank K (piece (sat n K J) d) = Module.finrank K (piece J d) := by
    by_contra hne
    have hlt := lt_of_le_of_ne (finrank_piece_le_of_le n K hle d) hne
    have h3 := prop E hlt
    have hsub : W n K (sat n K J) (d + E) ≤ W n K J (d + E) := fun x hx =>
      hE (d + E) (by omega) x.1 ((mem_homogeneousSubmodule _ _).1 x.2) hx
    have h1 := finrank_piece_add n K J (d + E)
    have h2 := finrank_piece_add n K (sat n K J) (d + E)
    have := finite_homogeneousSubmodule n K (d + E)
    have h4 : Module.finrank K (W n K (sat n K J) (d + E)) ≤ Module.finrank K (W n K J (d + E)) :=
      Submodule.finrank_mono hsub
    omega
  have hI := idealDegreePart_eq_of_le_of_finrank_eq n K hle d heq
  have hFmem : (⟨F, (mem_homogeneousSubmodule d F).2 hF⟩ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d)) ∈
      W n K (sat n K J) d := hsat
  rw [← hI] at hFmem
  exact hFmem
end S_MvPolynomial_mem_of_forall_exists_X_pow_mul_mem_of_finrank_piece_succ_eq_macaulayPow
end FermatProofs
end
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_mem_span_sup_linearForm_iff_forall_app_eq_zero_of_maximal_growth

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace LinearSectionMaximalGrowth

section ChartIdeal

variable {A : Type} [CommRing A] {n : ℕ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A

open FermatProofs.S_AlgebraicGeometry_ProjSpace_awayToSection_mk_mem_span_iff_exists_X_pow_mul_mem.ChartIdealSaturation (frac xpow)
theorem frac_mul (i : Fin (n + 1)) (e d : ℕ) (G : ↥(homogeneousSubmodule (Fin (n + 1)) A e))
    (F : ↥(homogeneousSubmodule (Fin (n + 1)) A d)) :
    frac i (e + d) ⟨(G : MvPolynomial (Fin (n + 1)) A) * (F : MvPolynomial (Fin (n + 1)) A),
      SetLike.mul_mem_graded G.2 F.2⟩ = frac i e G * frac i d F := by
  apply HomogeneousLocalization.val_injective
  simp only [frac, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mul]
  rw [Localization.mk_mul]
  congr 1
  ext
  simp [xpow, pow_add]

end ChartIdeal

section Alg

variable {K : Type} [Field K] {n : ℕ}

open FermatProofs.S_AlgebraicGeometry_ProjSpace_locallyOfFinitePresentation_comp_of_fg_of_ideal_basicOpen_eq_span.ProjectiveSpaceLemmas (coe_decompose)
theorem hcomp_mem_of_homogeneousIdeal {I : Ideal (MvPolynomial (Fin (n + 1)) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K)) {p : MvPolynomial (Fin (n + 1)) K}
    (hp : p ∈ I) (e : ℕ) : homogeneousComponent e p ∈ I := by
  have h := hI e hp
  rwa [coe_decompose] at h

theorem isHomogeneous_span {s : Set (MvPolynomial (Fin (n + 1)) K)}
    (hs : ∀ p ∈ s, ∃ e : ℕ, p.IsHomogeneous e) :
    (Ideal.span s).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) :=
  Ideal.homogeneous_span _ s fun p hp => by
    obtain ⟨e, he⟩ := hs p hp
    exact ⟨e, (mem_homogeneousSubmodule e p).mpr he⟩

theorem mem_span_monomial_of_isHomogeneous {c : MvPolynomial (Fin (n + 1)) K} {r t : ℕ}
    (hc : c.IsHomogeneous r) (ht : t ≤ r) :
    c ∈ Ideal.span ((fun μ => monomial μ (1 : K)) '' {μ : Fin (n + 1) →₀ ℕ | μ.degree = t}) := by
  rw [mem_ideal_span_monomial_image]
  intro xi hxi
  have hdeg : xi.degree = r := by
    have h := hc (mem_support_iff.mp hxi)
    rw [Finsupp.degree_eq_weight_one]
    exact h
  obtain ⟨g, hg, hgd⟩ := Finsupp.exists_le_degree_eq xi t (hdeg ▸ ht)
  exact ⟨g, hgd, hg⟩

theorem mem_span_homogPart {m : ℕ} (hm : 1 ≤ m) {s : Set (MvPolynomial (Fin (n + 1)) K)}
    (hs : ∀ p ∈ s, p.IsHomogeneous m) (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1)
    {G : MvPolynomial (Fin (n + 1)) K} {e : ℕ} (hG : G.IsHomogeneous e) (he : m ≤ e)
    (hGK : G ∈ Ideal.span s ⊔ Ideal.span {ℓ}) :
    G ∈ Ideal.span {f | f ∈ Ideal.span s ⊔ Ideal.span {ℓ} ∧ f.IsHomogeneous m} := by
  classical
  have hK : Ideal.span s ⊔ Ideal.span {ℓ} = Ideal.span (s ∪ {ℓ}) := (Submodule.span_union _ _).symm
  have hgen : ∀ g ∈ s ∪ {ℓ}, ∃ e : ℕ, g.IsHomogeneous e := by
    rintro g (hg | hg)
    · exact ⟨m, hs g hg⟩
    · exact ⟨1, by rw [Set.mem_singleton_iff.mp hg]; exact hℓ⟩
  rw [hK] at hGK
  obtain ⟨t, dg, c, hts, hprop, rfl⟩ :=
    MvPolynomial.exists_finset_sum_mul_eq_of_isHomogeneous_of_mem_span (s ∪ {ℓ}) hgen hG hGK
  refine Submodule.sum_mem _ fun g hg => ?_
  obtain ⟨hdle, hghom, hchom⟩ := hprop g hg
  by_cases hg0 : g = 0
  · rw [hg0, mul_zero]; exact Submodule.zero_mem _

  have hgK : g ∈ Ideal.span s ⊔ Ideal.span {ℓ} := by
    rw [hK]; exact Ideal.subset_span (hts hg)
  have hdgm : dg g ≤ m := by
    rcases hts hg with hgs | hgl
    · exact (hghom.inj_right (hs g hgs) hg0).le
    · rw [Set.mem_singleton_iff] at hgl
      have h1 : dg g = 1 := hghom.inj_right (hgl ▸ hℓ) hg0
      omega

  have hcmem := mem_span_monomial_of_isHomogeneous hchom (Nat.sub_le_sub_right he (dg g))

  refine Submodule.span_induction (p := fun x _ => x * g ∈ Ideal.span
      {f | f ∈ Ideal.span s ⊔ Ideal.span {ℓ} ∧ f.IsHomogeneous m}) ?_ ?_ ?_ ?_ hcmem
  · rintro _ ⟨μ, hμ, rfl⟩
    apply Ideal.subset_span
    refine ⟨Ideal.mul_mem_left _ _ hgK, ?_⟩
    have hmono : (monomial μ (1 : K)).IsHomogeneous (m - dg g) := isHomogeneous_monomial _ hμ
    have := hmono.mul hghom
    rwa [Nat.sub_add_cancel hdgm] at this
  · show (0 : MvPolynomial (Fin (n + 1)) K) * g ∈ _
    rw [zero_mul]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    show (x + y) * g ∈ _
    rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    show (r • x) * g ∈ _
    rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx

end Alg

end LinearSectionMaximalGrowth

open FermatProofs.S_AlgebraicGeometry_ProjSpace_awayToSection_mk_mem_span_iff_exists_X_pow_mul_mem.ChartIdealSaturation (frac frac_add)
open FermatProofs.S_MvPolynomial_relation_mem_span_of_forall_finrank_piece_succ_le.LinearSyzygies (ell_isHomogeneous)
open LinearSectionMaximalGrowth in

theorem _root_.AlgebraicGeometry.ProjSpace.mem_span_sup_linearForm_iff_forall_app_eq_zero_of_maximal_growth
    (n m : ℕ) (hm : 1 ≤ m) (k : Type) [Field k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) k), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (hZ : (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)))
    (a : Fin (n + 1) → k)
    (hgrowth' :
      let J' : Ideal (MvPolynomial (Fin (n + 1)) k) :=
        Ideal.span {f | f ∈ J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧ f.IsHomogeneous m}
      Module.finrank k (piece J' (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J' m))) :
    ∀ (𝓘ℓ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).IdealSheafData),
        (∀ i : Fin (n + 1),
        𝓘ℓ.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i) (ProjSpace.X_mem_one k n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (G : MvPolynomial (Fin (n + 1)) k) (hG : G.IsHomogeneous d),
          G ∈ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧
          s = Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mpr hG⟩
                  den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) }) →
        ∀ (Z' : Scheme.{0}) (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι'],
          ι'.ker = ιk.ker ⊔ 𝓘ℓ →
          let J' : Ideal (MvPolynomial (Fin (n + 1)) k) :=
            Ideal.span {f | f ∈ J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧ f.IsHomogeneous m}
          (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J' ↔ ∀ i : Fin (n + 1), (ι'.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)) := by
  classical
  intro 𝓘ℓ h𝓘ℓ Z' ι' _ hker
  dsimp only
  dsimp only at hgrowth'
  obtain ⟨s, hs, rfl⟩ := hJ
  intro d hd F hF

  set ℓ : MvPolynomial (Fin (n + 1)) k := ∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j with hℓ
  have hℓ1 : ℓ.IsHomogeneous 1 := ell_isHomogeneous a
  let U : Fin (n + 1) → (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).affineOpens := fun i =>
    ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i),
      Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
        (ProjSpace.X_mem_one k n i) one_pos⟩
  have hJhom : (Ideal.span s).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) k) :=
    isHomogeneous_span fun p hp => ⟨m, hs p hp⟩
  have hLhom : (Ideal.span {ℓ}).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) k) :=
    isHomogeneous_span fun p hp => ⟨1, by rw [Set.mem_singleton_iff.mp hp]; exact hℓ1⟩

  have memker : ∀ (i : Fin (n + 1)) (x : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))),
      ι'.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)) x = 0 ↔
        x ∈ ιk.ker.ideal (U i) ⊔ 𝓘ℓ.ideal (U i) := by
    intro i x
    have h1 : ι'.ker.ideal (U i) = RingHom.ker (ι'.app (U i)).hom := Scheme.Hom.ker_apply ι' (U i)
    rw [hker] at h1
    constructor
    · intro hx
      have hx' : x ∈ RingHom.ker (ι'.app (U i)).hom := hx
      rw [← h1] at hx'
      exact hx'
    · intro hx
      have hx' : x ∈ (ιk.ker ⊔ 𝓘ℓ).ideal (U i) := hx
      rw [h1] at hx'
      exact hx'
  have memkerZ : ∀ (i : Fin (n + 1)) (x : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))),
      ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)) x = 0 ↔
        x ∈ ιk.ker.ideal (U i) := by
    intro i x
    rw [Scheme.Hom.ker_apply ιk (U i)]
    exact Iff.rfl
  constructor
  ·
    intro hFJ' i
    have hFK : F ∈ Ideal.span s ⊔ Ideal.span {ℓ} := Ideal.span_le.mpr (fun f hf => hf.1) hFJ'
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hFK
    have hFeq : F = homogeneousComponent d p + homogeneousComponent d q := by
      rw [← map_add, hpq, homogeneousComponent_of_mem ((mem_homogeneousSubmodule d F).mpr hF), ite_eq_left rfl]
    have hp' : homogeneousComponent d p ∈ Ideal.span s := hcomp_mem_of_homogeneousIdeal hJhom hp d
    have hq' : homogeneousComponent d q ∈ Ideal.span {ℓ} := hcomp_mem_of_homogeneousIdeal hLhom hq d
    have hsplit : (⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ :
        ↥(homogeneousSubmodule (Fin (n + 1)) k d)) =
        ⟨homogeneousComponent d p, homogeneousComponent_mem d p⟩ +
          ⟨homogeneousComponent d q, homogeneousComponent_mem d q⟩ := Subtype.ext hFeq
    show (ι'.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
      ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
        (frac i d ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩)) = 0
    rw [hsplit, frac_add, map_add, map_add]
    have hpmem : (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
        (frac i d ⟨homogeneousComponent d p, homogeneousComponent_mem d p⟩) ∈
          ιk.ker.ideal (U i) ⊔ 𝓘ℓ.ideal (U i) := by
      apply Submodule.mem_sup_left
      exact (memkerZ i _).mp ((hZ d hd (homogeneousComponent d p) (homogeneousComponent_isHomogeneous d p)).mp hp' i)
    have hqmem : (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
        (frac i d ⟨homogeneousComponent d q, homogeneousComponent_mem d q⟩) ∈
          ιk.ker.ideal (U i) ⊔ 𝓘ℓ.ideal (U i) := by
      apply Submodule.mem_sup_right
      rw [h𝓘ℓ i]
      exact Ideal.subset_span ⟨d, homogeneousComponent d q, homogeneousComponent_isHomogeneous d q, hq', rfl⟩
    rw [(memker i _).mpr hpmem, (memker i _).mpr hqmem, add_zero]
  ·
    intro hvan

    obtain ⟨𝓘V, h𝓘V⟩ := AlgebraicGeometry.ProjSpace.exists_idealSheafData_ideal_basicOpen_eq_span n k
      (Ideal.span { F : MvPolynomial (Fin (n + 1)) k | ∃ (d : ℕ) (hF : F.IsHomogeneous d), m ≤ d ∧
            ∀ i : Fin (n + 1),
            ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0 })
    have hVker : 𝓘V = ιk.ker :=
      AlgebraicGeometry.ProjSpace.eq_ker_of_ideal_basicOpen_eq_span_of_isClosedImmersion n k Zk ιk inferInstance m 𝓘V h𝓘V
    have hIV_le : Ideal.span { F : MvPolynomial (Fin (n + 1)) k | ∃ (d : ℕ) (hF : F.IsHomogeneous d), m ≤ d ∧
            ∀ i : Fin (n + 1),
            ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0 } ≤ Ideal.span s ⊔ Ideal.span {ℓ} :=
      Ideal.span_le.mpr fun G ⟨e, hG, hme, hv⟩ => Submodule.mem_sup_left ((hZ e hme G hG).mpr hv)
    have comp_eq_chart : ∀ i : Fin (n + 1), ∃ N : ℕ, MvPolynomial.X i ^ N * F ∈ Ideal.span s ⊔ Ideal.span {ℓ} := by
      intro i
      apply (AlgebraicGeometry.ProjSpace.awayToSection_mk_mem_span_iff_exists_X_pow_mul_mem n k
        (Ideal.span s ⊔ Ideal.span {ℓ}) i d F hF).mp
      have hx := (memker i _).mp (hvan i)
      refine (show ιk.ker.ideal (U i) ⊔ 𝓘ℓ.ideal (U i) ≤ _ from sup_le ?_ ?_) hx
      · rw [← hVker, h𝓘V i]
        apply Ideal.span_mono
        rintro _ ⟨e, G, hG, hGV, rfl⟩
        exact ⟨e, G, hG, hIV_le hGV, rfl⟩
      · rw [h𝓘ℓ i]
        apply Ideal.span_mono
        rintro _ ⟨e, G, hG, hGL, rfl⟩
        exact ⟨e, G, hG, Submodule.mem_sup_right hGL, rfl⟩
    choose N hN using comp_eq_chart
    exact MvPolynomial.mem_of_forall_exists_X_pow_mul_mem_of_finrank_piece_succ_eq_macaulayPow n m hm k _
      ⟨{f | f ∈ Ideal.span s ⊔ Ideal.span {ℓ} ∧ f.IsHomogeneous m}, fun p hp => hp.2, rfl⟩ hgrowth' d hd F hF
      (fun i => ⟨N i, mem_span_homogPart hm hs ℓ hℓ1 ((MvPolynomial.isHomogeneous_X_pow i (N i)).mul hF)
        (le_trans hd (Nat.le_add_left d (N i))) (hN i)⟩)

end
end S_AlgebraicGeometry_ProjSpace_mem_span_sup_linearForm_iff_forall_app_eq_zero_of_maximal_growth
end FermatProofs
end
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_linearForm_section_maximal_growth

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

theorem _root_.AlgebraicGeometry.ProjSpace.exists_linearForm_section_maximal_growth
    (n m : ℕ) (hm : 1 ≤ m) (k : Type) [Field k] [Infinite k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) k), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank k (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J m)))
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (hZ : (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0))) :
    ∃ a : Fin (n + 1) → k,

      (∀ (i : Fin (n + 1)) (t : Γ(Zk, ιk ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))),
        (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
            (HomogeneousLocalization.mk
              { deg := 1
                num := ⟨(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j), (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
                  (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X (a j) j)⟩
                den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow i 1)⟩
                den_mem := ⟨1, rfl⟩ }))) * t = 0 → t = 0) ∧

      (∀ (𝓘ℓ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).IdealSheafData),
        (∀ i : Fin (n + 1),
        𝓘ℓ.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i) (ProjSpace.X_mem_one k n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (G : MvPolynomial (Fin (n + 1)) k) (hG : G.IsHomogeneous d),
          G ∈ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧
          s = Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mpr hG⟩
                  den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) }) →
        ∀ (Z' : Scheme.{0}) (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι'],
          ι'.ker = ιk.ker ⊔ 𝓘ℓ →
          let J' : Ideal (MvPolynomial (Fin (n + 1)) k) :=
            Ideal.span {f | f ∈ J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧ f.IsHomogeneous m}
          Module.finrank k (piece J' (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J' m)) ∧
          (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J' ↔ ∀ i : Fin (n + 1), (ι'.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)) ∧
          (0 < Module.finrank k (piece J m) → Module.finrank k (piece J' m) < Module.finrank k (piece J m))) := by
  classical
  obtain ⟨G₁, hG₁0, hG₁⟩ :=
    MvPolynomial.exists_forall_eval_ne_zero_mem_of_mul_mem_of_finrank_piece_succ_eq_macaulayPow n m k J hJ hmax
  obtain ⟨G₂, hG₂0, hG₂⟩ :=
    MvPolynomial.exists_forall_eval_ne_zero_mem_of_mul_mem_and_finrank_piece_sup_eq_macaulayPow n m k J hJ hmax

  obtain ⟨a, ha⟩ : ∃ a : Fin (n + 1) → k, MvPolynomial.eval a (G₁ * G₂) ≠ 0 := by
    by_contra h
    push Not at h
    exact mul_ne_zero hG₁0 hG₂0 (MvPolynomial.funext fun x => by rw [h x, map_zero])
  have ha₁ : MvPolynomial.eval a G₁ ≠ 0 := fun h0 => ha (by rw [map_mul, h0, zero_mul])
  have ha₂ : MvPolynomial.eval a G₂ ≠ 0 := fun h0 => ha (by rw [map_mul, h0, mul_zero])
  have hnzd := hG₁ a ha₁
  obtain ⟨-, hgrowth, hsum⟩ := hG₂ a ha₂
  refine ⟨a, AlgebraicGeometry.ProjSpace.app_awayToSection_linearForm_mul_eq_zero_imp_of_forall_mul_mem_imp n m k J Zk ιk hZ a hnzd,
    fun 𝓘ℓ h𝓘 Z' ι' _ hker => ?_⟩
  obtain ⟨hii, hiv⟩ := MvPolynomial.finrank_piece_span_sup_linearForm_eq_macaulayPow_and_lt n m hm k J hJ a hgrowth hsum
  exact ⟨hii, AlgebraicGeometry.ProjSpace.mem_span_sup_linearForm_iff_forall_app_eq_zero_of_maximal_growth n m hm k J hJ Zk ιk hZ a hii
    𝓘ℓ h𝓘 Z' ι' hker, hiv⟩
end S_AlgebraicGeometry_ProjSpace_exists_linearForm_section_maximal_growth
end FermatProofs
end
