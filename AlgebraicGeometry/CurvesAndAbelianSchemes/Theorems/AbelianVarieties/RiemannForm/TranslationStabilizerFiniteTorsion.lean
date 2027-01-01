import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.TranslationStabilizerSubgroup
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.TranslationStabilizerClosed
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianReducedClosedSubgroup
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianSmoothIdentityComponentPerfectField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullTorsionPointsCardinality
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiFinite.FiniteOfRelativeDimensionZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.FinitePointsOfFinite
namespace FermatProofs.S_AlgebraicGeometry_RiemannForm_finite_setOf_nonempty_pullback_translation_iso_of_finite_torsion


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm Topology

namespace TranslationKernelFinite

theorem eq_zero_of_pow_le {ℓ n C : ℕ} (hℓ : 2 ≤ ℓ) (h : ∀ r : ℕ, (ℓ ^ r) ^ (2 * n) ≤ C) : n = 0 := by
  by_contra hn
  have hr := h C
  have h1 : 1 ≤ 2 * n := by omega
  have hge : ℓ ^ C ≤ (ℓ ^ C) ^ (2 * n) := by
    calc ℓ ^ C = (ℓ ^ C) ^ 1 := (pow_one _).symm
      _ ≤ (ℓ ^ C) ^ (2 * n) := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) h1
  have h2C : 2 ^ C ≤ ℓ ^ C := Nat.pow_le_pow_left hℓ C
  have hlt : C < 2 ^ C := Nat.lt_two_pow_self
  omega

theorem exists_lift_of_mem_range {k : Type} [Field k] {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i] [IsReduced X]
    (x : Spec (CommRingCat.of k) ⟶ Y) (hx : x.base (IsLocalRing.closedPoint k) ∈ Set.range i.base) :
    ∃ x' : Spec (CommRingCat.of k) ⟶ X, x' ≫ i = x := by
  refine ⟨IsClosedImmersion.lift i x ?_, IsClosedImmersion.lift_fac _ _ _⟩

  have hX : (⊥ : X.IdealSheafData) = Scheme.IdealSheafData.vanishingIdeal ⊤ := by
    rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot]
  have hi : i.ker = Scheme.IdealSheafData.vanishingIdeal ⟨Set.range i.base, i.isClosedEmbedding.isClosed_range⟩ := by
    rw [← Scheme.IdealSheafData.map_bot, hX, Scheme.IdealSheafData.map_vanishingIdeal]
    congr 1; ext1
    simp [i.isClosedEmbedding.isClosed_range.closure_eq]
  have hSpec : (⊥ : (Spec (CommRingCat.of k)).IdealSheafData) = Scheme.IdealSheafData.vanishingIdeal ⊤ := by
    rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot]
  have hxk : x.ker = Scheme.IdealSheafData.vanishingIdeal ⟨closure (Set.range x.base), isClosed_closure⟩ := by
    rw [← Scheme.IdealSheafData.map_bot, hSpec, Scheme.IdealSheafData.map_vanishingIdeal]
    congr 1; ext1; simp
  rw [hi, hxk]
  apply Scheme.IdealSheafData.vanishingIdeal_antimono

  change closure (Set.range x.base) ⊆ Set.range i.base
  rw [(i.isClosedEmbedding.isClosed_range).closure_subset_iff]
  rintro _ ⟨p, rfl⟩
  rw [Subsingleton.elim p (IsLocalRing.closedPoint k)]
  exact hx

section Transport
variable {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)

theorem mul_val_congr {T : Scheme.{0}} {t t' : T ⟶ Spec (CommRingCat.of R)} (h : t = t') (x y : SchemeHomOver t f) :
    (L.mul t' ⟨x.1, h ▸ x.2⟩ ⟨y.1, h ▸ y.2⟩).1 = (L.mul t x y).1 := by
  subst h; rfl

theorem one_val_congr {T : Scheme.{0}} {t t' : T ⟶ Spec (CommRingCat.of R)} (h : t = t') :
    (L.one t').1 = (L.one t).1 := by
  subst h; rfl

end Transport

end TranslationKernelFinite

open TranslationKernelFinite in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (hfin : {Q : L.AlgPoints hc k | (∃ n : ℕ, ℓ ^ n • Q = 0) ∧
      Nonempty ((Scheme.Modules.pullback (translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))).obj 𝓜 ≅ 𝓜)}.Finite) :
    {Q : L.AlgPoints hc k |
      Nonempty ((Scheme.Modules.pullback (translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))).obj 𝓜 ≅ 𝓜)}.Finite := by
  classical
  obtain ⟨H, hHiff⟩ :=
    AlgebraicGeometry.RiemannForm.exists_addSubgroup_mem_iff_nonempty_pullback_translation_iso k f L hc 𝓜
  obtain ⟨Z, hZ, hZiff⟩ :=
    AlgebraicGeometry.RiemannForm.exists_isClosed_mem_iff_nonempty_pullback_translation_iso k f L hc hA 𝓜 h𝓜
  have hH : ∀ Q : L.AlgPoints hc k,
      Q ∈ H ↔ (RelativeGroupLaw.AlgPoints.toPoint Q).1.base (IsLocalRing.closedPoint k) ∈ Z := fun Q =>
    (hHiff Q).trans (hZiff Q).symm

  suffices hHfin : (H : Set (L.AlgPoints hc k)).Finite by
    refine hHfin.subset ?_
    intro Q hQ
    exact (hHiff Q).2 hQ
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  let pt := IsLocalRing.closedPoint k
  have hk1 : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (CommRingCat.of k)) := specMap_algebraMap_self

  let v : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f → L.AlgPoints hc k :=
    fun x => RelativeGroupLaw.AlgPoints.ofPoint (ofUnitPt f x)
  have hvZ : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, x.1.base pt ∈ Z ↔ v x ∈ H :=
    fun x => (hH (v x)).symm

  have hone : (L.one (𝟙 (Spec (CommRingCat.of k)))).1.base pt ∈ Z := by
    have h0 := (hH 0).1 H.zero_mem
    rw [RelativeGroupLaw.AlgPoints.toPoint_zero] at h0
    rw [one_val_congr L hk1]
    exact h0
  have hmul : ∀ x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      x.1.base pt ∈ Z → y.1.base pt ∈ Z → (L.mul (𝟙 (Spec (CommRingCat.of k))) x y).1.base pt ∈ Z := by
    intro x y hx hy
    have hxy := (hH _).1 (H.add_mem ((hvZ x).1 hx) ((hvZ y).1 hy))
    rw [RelativeGroupLaw.AlgPoints.toPoint_add] at hxy
    have e := mul_val_congr L hk1 (RelativeGroupLaw.AlgPoints.toPoint (v x)) (RelativeGroupLaw.AlgPoints.toPoint (v y))
    rw [← e] at hxy
    exact hxy
  obtain ⟨Hs, i, LH, hci, hred, hrange, hcompat⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem
      k f L Z hZ hone hmul
  have : IsClosedImmersion i := hci
  have : IsReduced Hs := hred

  have hval : ∀ {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t (i ≫ f)),
      (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)).1 = x.1 ≫ i := fun x => rfl
  have hcH : LH.IsCommutative := by
    intro T t x y
    have h1 := hcompat t x y
    have h2 := hcompat t y x
    rw [hc.mul_comm] at h1
    have h3 := congrArg Subtype.val (h1.trans h2.symm)
    rw [hval, hval] at h3
    exact Subtype.ext ((cancel_mono i).1 h3)

  obtain ⟨B, j, LB, n, hcj, hirr, hsm, -, -, -, hdimB, hyp378, hcommB, S, hSfin, hcos⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isClosedImmersion_smoothOfRelativeDimension_range_eq_connectedComponent_of_perfectField
      k LH
  have hcB : LB.IsCommutative := hcommB hcH
  have : IsClosedImmersion j := hcj
  have : IrreducibleSpace B := hirr
  have : SmoothOfRelativeDimension n (j ≫ i ≫ f) := hsm

  let fB : B ⟶ Spec (CommRingCat.of k) := j ≫ i ≫ f
  have hfibB : ∀ s : ↥(Spec (CommRingCat.of k)), fB.base ⁻¹' {s} = Set.univ := fun s =>
    Set.eq_univ_of_forall fun b => Subsingleton.elim _ _
  have hAB : AbelianSchemePropertyBundle k fB :=
    { smooth := SmoothOfRelativeDimension.smooth (n := n) (f := fB)
      proper := inferInstance
      connectedFibres := fun s => by rw [hfibB]; exact isConnected_univ
      hasGroupLaw := ⟨LB⟩ }
  have hdimB' : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(fB.base ⁻¹' {s}) = n := fun s => by
    rw [hfibB, IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ B).isHomeomorph]
    exact hdimB

  have hℓr : ∀ r : ℕ, ((ℓ ^ r : ℕ) : k) ≠ 0 := fun r => by
    rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ
  have hcardB : ∀ r : ℕ, Nat.card (Submodule.torsionBy ℤ (LB.AlgPoints hcB k) ((ℓ ^ r : ℕ) : ℤ)) = (ℓ ^ r) ^ (2 * n) :=
    fun r => GoodReductionJacobian.RelativeGroupLaw.natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq
      LB hcB hAB n hdimB' k (ℓ ^ r) (hℓr r)

  let ι : SchemeHomOver (i ≫ f) f := ⟨i, rfl⟩
  let κ : SchemeHomOver (j ≫ i ≫ f) (i ≫ f) := ⟨j, rfl⟩
  let φpt : LB.AlgPoints hcB k → L.AlgPoints hc k := fun b =>
    RelativeGroupLaw.AlgPoints.ofPoint
      (NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.AlgPoints.toPoint b) κ) ι)
  have hφadd : ∀ b b' : LB.AlgPoints hcB k, φpt (b + b') = φpt b + φpt b' := by
    intro b b'
    apply RelativeGroupLaw.AlgPoints.toPoint_injective
    simp only [φpt, RelativeGroupLaw.AlgPoints.toPoint_ofPoint, RelativeGroupLaw.AlgPoints.toPoint_add]
    rw [hyp378, hcompat]
  let φ : LB.AlgPoints hcB k →+ L.AlgPoints hc k := AddMonoidHom.mk' φpt hφadd
  have hφval : ∀ b, (RelativeGroupLaw.AlgPoints.toPoint (φ b)).1 = (RelativeGroupLaw.AlgPoints.toPoint b).1 ≫ j ≫ i :=
    fun b => rfl
  have hφinj : Function.Injective φ := by
    intro b b' hbb'
    have h1 := congrArg (fun x => (RelativeGroupLaw.AlgPoints.toPoint x).1) hbb'
    simp only [hφval] at h1
    apply RelativeGroupLaw.AlgPoints.toPoint_injective
    apply Subtype.ext
    exact (cancel_mono (j ≫ i)).1 h1
  have hφH : ∀ b, φ b ∈ H := fun b => by
    rw [hH, ← hrange]
    exact ⟨j.base ((RelativeGroupLaw.AlgPoints.toPoint b).1.base pt), by rw [hφval]; rfl⟩

  let w : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f) → L.AlgPoints hc k :=
    fun s => v (NeronModelInfra.schemeHomOverComp s ι)
  let S' : Set (L.AlgPoints hc k) := w '' S
  have hS' : S'.Finite := hSfin.image w
  have hcosA : ∀ x : L.AlgPoints hc k, x ∈ H → ∃ s ∈ S', ∃ b, x = s + φ b := by
    intro x hx
    have hxZ : (RelativeGroupLaw.AlgPoints.toPoint x).1.base pt ∈ Z := (hH x).1 hx
    rw [← hrange] at hxZ
    obtain ⟨x', hx'⟩ := exists_lift_of_mem_range i (RelativeGroupLaw.AlgPoints.toPoint x).1 hxZ
    let xpt : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f) :=
      ⟨x', by rw [← Category.assoc, hx', (RelativeGroupLaw.AlgPoints.toPoint x).2, hk1]⟩
    obtain ⟨s, hs, a, ha⟩ := hcos xpt
    refine ⟨w s, ⟨s, hs, rfl⟩, RelativeGroupLaw.AlgPoints.ofPoint ⟨a.1, by rw [a.2, hk1]⟩, ?_⟩
    have h1 : NeronModelInfra.schemeHomOverComp xpt ι =
        L.mul (𝟙 _) (NeronModelInfra.schemeHomOverComp s ι)
          (NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp a κ) ι) := by
      rw [ha, hcompat]
    have h2 := congrArg Subtype.val h1
    apply RelativeGroupLaw.AlgPoints.toPoint_injective
    apply Subtype.ext
    rw [RelativeGroupLaw.AlgPoints.toPoint_add,
      ← mul_val_congr L hk1 (RelativeGroupLaw.AlgPoints.toPoint (w s)) (RelativeGroupLaw.AlgPoints.toPoint (φ _))]
    change x' ≫ i = _ at h2
    rw [hx'] at h2
    exact h2

  set Kt : Set (L.AlgPoints hc k) := {Q : L.AlgPoints hc k | (∃ n : ℕ, ℓ ^ n • Q = 0) ∧
      Nonempty ((Scheme.Modules.pullback (translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))).obj 𝓜 ≅ 𝓜)}
    with hKt
  have : Finite Kt := hfin.to_subtype
  have hcount : ∀ r : ℕ, (ℓ ^ r) ^ (2 * n) ≤ Nat.card Kt := by
    intro r
    rw [← hcardB r]
    have hmemK : ∀ b : Submodule.torsionBy ℤ (LB.AlgPoints hcB k) ((ℓ ^ r : ℕ) : ℤ), φ (b : LB.AlgPoints hcB k) ∈ Kt := by
      intro b
      rw [hKt]
      refine ⟨⟨r, ?_⟩, (hHiff _).1 (hφH _)⟩
      have hb := (Submodule.mem_torsionBy_iff _ _).1 b.2
      rw [natCast_zsmul] at hb
      rw [← map_nsmul, hb, map_zero]
    let ψ : Submodule.torsionBy ℤ (LB.AlgPoints hcB k) ((ℓ ^ r : ℕ) : ℤ) → Kt := fun b => ⟨φ b, hmemK b⟩
    have hψ : Function.Injective ψ := by
      intro b b' hbb'
      have h1 := congrArg Subtype.val hbb'
      exact Subtype.ext (hφinj h1)
    exact Nat.card_le_card_of_injective ψ hψ
  have hn : n = 0 := eq_zero_of_pow_le (Fact.out : ℓ.Prime).two_le hcount
  subst hn

  have : QuasiCompact fB := inferInstance
  have : IsFinite fB := AlgebraicGeometry.IsFinite.of_smoothOfRelativeDimension_zero_of_field fB
  have : Finite (SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k k))) fB) :=
    AlgebraicGeometry.finite_schemeHomOver_of_isFinite fB k _
  have : Finite (LB.AlgPoints hcB k) :=
    Finite.of_injective _ RelativeGroupLaw.AlgPoints.toPoint_injective
  have : Finite S' := hS'.to_subtype

  refine (Set.finite_range (fun p : S' × LB.AlgPoints hcB k => (p.1 : L.AlgPoints hc k) + φ p.2)).subset ?_
  intro x hx
  obtain ⟨s, hs, b, hb⟩ := hcosA x hx
  exact ⟨(⟨s, hs⟩, b), hb.symm⟩
end
end S_AlgebraicGeometry_RiemannForm_finite_setOf_nonempty_pullback_translation_iso_of_finite_torsion
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm

theorem AlgebraicGeometry.RiemannForm.finite_setOf_nonempty_pullback_translation_iso_of_finite_torsion
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (hfin : {Q : L.AlgPoints hc k | (∃ n : ℕ, ℓ ^ n • Q = 0) ∧
      Nonempty ((Scheme.Modules.pullback (translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))).obj 𝓜 ≅ 𝓜)}.Finite) :
    {Q : L.AlgPoints hc k |
      Nonempty ((Scheme.Modules.pullback (translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))).obj 𝓜 ≅ 𝓜)}.Finite := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RiemannForm_finite_setOf_nonempty_pullback_translation_iso_of_finite_torsion.solution
end
