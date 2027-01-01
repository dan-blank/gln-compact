import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.InvertibleSheaf.CubePullbackFormula
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.RegularRings.UniqueFactorization
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalMaps.KrullIndeterminacyCodimensionOne
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Schemes.ProperIrreducibleBasicOpen
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorPower
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.CubeSectionSupport
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.JacobsonOfFiniteType
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.MorphismFromSections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianIntegralOverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianGeometricallyIntegralOverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TheoremOfTheCube
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ProjectiveEmbedding.CubeFiniteBySections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ProjectiveEmbedding.TensorPowerBasePointFree
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_forall_nonempty_pullback_translate_tensor_iso


universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory"

open scoped CategoryTheory.MonObj

noncomputable section

namespace TheoremOfTheSquare

section Pull

variable {S T V : Scheme.{u}}

open FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing.TheoremOfCubeClasses (pullbackClass₂)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction (cls_congr)
theorem pullbackClass_id (A : T.Modules) : pullbackClass₂ (𝟙 T) A = toSkeleton A :=
  cls_congr ((Scheme.Modules.pullbackId T).app A)

end Pull

section Main

variable (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)] (L : X.Modules)

open FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing.TheoremOfCubeClasses (pullbackClass₂)
noncomputable abbrev Λ {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ Over.mk t) : Skeleton T.left.Modules :=
  pullbackClass₂ g.left L

theorem Λ_const (hL : Scheme.Modules.IsInvertible L) (T : Over (Spec (CommRingCat.of k)))
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    Λ k t L (toUnit T ≫ x) = 1 :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_forall_nonempty_pullback_translate_tensor_iso_monoidalV2.TheoremOfTheSquare.Λ_const k t L hL T x

theorem Λ_id : Λ k t L (𝟙 (Over.mk t)) = toSkeleton L := by
  rw [Λ, Over.id_left]
  exact pullbackClass_id L

end Main

end TheoremOfTheSquare

end

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_forall_nonempty_pullback_translate_tensor_iso_monoidalV2 (TheoremOfTheSquare.main)
theorem _root_.AlgebraicGeometry.Scheme.Modules.forall_nonempty_pullback_translate_tensor_iso
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    Nonempty (
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ x)).left).obj L ⊗
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ y)).left).obj L ≅
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (x * y))).left).obj L ⊗
      L) :=
  TheoremOfTheSquare.main k t L hsm hpr hgc hL x y
end S_AlgebraicGeometry_Scheme_Modules_forall_nonempty_pullback_translate_tensor_iso
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_isInvertible_pullbackSection_eq_zero_iff_notMem_of_isAffineOpen


universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry TopologicalSpace"

namespace WeilDivisorCartier

section SpreadOut

variable {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
  (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S p]

lemma exists_notMem_mul_mem (𝔞 : Ideal R) (h𝔞 : 𝔞.FG) (g : R)
    (h : 𝔞.map (algebraMap R S) = Ideal.span {algebraMap R S g}) :
    ∃ f ∉ p, (∀ a ∈ 𝔞, ∃ r : R, f * a = r * g) ∧ f * g ∈ 𝔞 := by
  classical
  obtain ⟨s, hs⟩ := h𝔞

  have hgen : ∀ a ∈ s, ∃ fa ∉ p, ∃ r : R, fa * a = r * g := by
    intro a ha
    have haS : algebraMap R S a ∈ Ideal.span {algebraMap R S g} :=
      h ▸ Ideal.mem_map_of_mem _ (hs ▸ Ideal.subset_span ha)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp haS
    obtain ⟨⟨r, u⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl c
    have h1 : algebraMap R S (r * g) = algebraMap R S ((u : R) * a) := by
      rw [map_mul, map_mul, ← hc, ← IsLocalization.mk'_spec S r u]
      ring
    obtain ⟨v, hv⟩ := (IsLocalization.eq_iff_exists p.primeCompl S).mp h1
    refine ⟨(v : R) * u, ?_, v * r, ?_⟩
    · exact fun hmem => ((p.primeCompl).mul_mem v.2 u.2) hmem
    · calc (v : R) * u * a = v * (u * a) := by ring
        _ = v * (r * g) := hv.symm
        _ = v * r * g := by ring
  choose! fa hfa r hr using hgen

  have hgS : algebraMap R S g ∈ 𝔞.map (algebraMap R S) :=
    h ▸ Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨⟨a₀, u₀⟩, hau⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl S).mp hgS
  have h2 : algebraMap R S (g * u₀) = algebraMap R S a₀ := by
    rw [map_mul]; exact hau
  obtain ⟨v₀, hv₀⟩ := (IsLocalization.eq_iff_exists p.primeCompl S).mp h2
  let f₀ : R := v₀ * u₀
  have hf₀ : f₀ ∉ p := fun hmem => ((p.primeCompl).mul_mem v₀.2 u₀.2) hmem
  have hf₀g : f₀ * g ∈ 𝔞 := by
    have : f₀ * g = v₀ * a₀ := by
      calc f₀ * g = (v₀ : R) * (g * u₀) := by simp only [f₀]; ring
        _ = v₀ * a₀ := hv₀
    rw [this]
    exact Ideal.mul_mem_left _ _ a₀.2
  refine ⟨f₀ * ∏ a ∈ s, fa a, ?_, ?_, ?_⟩
  · intro hmem
    have hprod : (∏ a ∈ s, fa a) ∈ p.primeCompl :=
      Submonoid.prod_mem _ fun a ha => hfa a ha
    exact ((p.primeCompl).mul_mem hf₀ hprod) hmem
  · intro a ha
    rw [← hs] at ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · intro a ha
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem fa ha
      refine ⟨f₀ * c * r a, ?_⟩
      rw [hc]
      calc f₀ * (fa a * c) * a = f₀ * c * (fa a * a) := by ring
        _ = f₀ * c * (r a * g) := by rw [hr a ha]
        _ = f₀ * c * r a * g := by ring
    · exact ⟨0, by simp⟩
    · rintro a b - - ⟨ra, hra⟩ ⟨rb, hrb⟩
      exact ⟨ra + rb, by rw [mul_add, hra, hrb, add_mul]⟩
    · rintro c a - ⟨ra, hra⟩
      exact ⟨c * ra, by rw [smul_eq_mul, mul_left_comm, hra, mul_assoc]⟩
  · have : f₀ * (∏ a ∈ s, fa a) * g = (∏ a ∈ s, fa a) * (f₀ * g) := by ring
    rw [this]
    exact Ideal.mul_mem_left _ _ hf₀g

lemma map_eq_span_of_away {𝔞 : Ideal R} {f g : R} (h1 : ∀ a ∈ 𝔞, ∃ r : R, f * a = r * g)
    (h2 : f * g ∈ 𝔞) (T : Type*) [CommRing T] [Algebra R T] [IsLocalization.Away f T] :
    𝔞.map (algebraMap R T) = Ideal.span {algebraMap R T g} := by
  have hfu : IsUnit (algebraMap R T f) := IsLocalization.Away.algebraMap_isUnit f
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    obtain ⟨r, hr⟩ := h1 a ha
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    refine ⟨hfu.unit⁻¹ * algebraMap R T r, ?_⟩
    rw [mul_assoc, ← map_mul, ← hr, map_mul, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
  · rw [Ideal.span_singleton_le_iff_mem]
    have := Ideal.mem_map_of_mem (algebraMap R T) h2
    rw [map_mul] at this
    exact (Ideal.unit_mul_mem_iff_mem _ hfu).mp this

end SpreadOut

section UFD

variable {S : Type*} [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S]

omit [IsDomain S] [UniqueFactorizationMonoid S] in

lemma prod_dvd_of_forall_prime_dvd {ι : Type*} (s : Finset ι) (π : ι → S)
    (hπ : ∀ i ∈ s, Prime (π i)) (hne : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ π i ∣ π j)
    (a : S) (ha : ∀ i ∈ s, π i ∣ a) : (∏ i ∈ s, π i) ∣ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hs : (∏ j ∈ s, π j) ∣ a :=
      ih (fun j hj => hπ j (Finset.mem_insert_of_mem hj))
        (fun j hj j' hj' => hne j (Finset.mem_insert_of_mem hj) j' (Finset.mem_insert_of_mem hj'))
        (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    obtain ⟨c, rfl⟩ := hs
    have hpi : Prime (π i) := hπ i (Finset.mem_insert_self i s)
    rcases hpi.dvd_or_dvd (ha i (Finset.mem_insert_self i s)) with h | h
    · obtain ⟨j, hj, hij⟩ := (Prime.dvd_finsetProd_iff hpi _).mp h
      exact absurd hij (hne i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj)
        (fun e => hi (e ▸ hj)))
    · rw [mul_comm]
      exact mul_dvd_mul_left _ h

lemma exists_eq_span_singleton_of_radical (J : Ideal S) (hJ0 : J ≠ ⊥) (hJrad : J.IsRadical)
    (hfin : J.minimalPrimes.Finite)
    (hht : ∀ Q ∈ J.minimalPrimes, ∀ P : Ideal S, P.IsPrime → P ≠ ⊥ → P ≤ Q → P = Q) :
    ∃ γ : S, J = Ideal.span {γ} := by
  classical

  have hgen : ∀ Q ∈ J.minimalPrimes, ∃ π : S, Prime π ∧ Q = Ideal.span {π} := by
    intro Q hQ
    have hQp : Q.IsPrime := hQ.1.1
    have hQ0 : Q ≠ ⊥ := fun h => hJ0 (le_bot_iff.mp (h ▸ hQ.1.2))
    obtain ⟨π, hπQ, hπ⟩ := hQp.exists_mem_prime_of_ne_bot hQ0
    refine ⟨π, hπ, (hht Q hQ _ ((Ideal.span_singleton_prime hπ.ne_zero).mpr hπ) ?_
      ((Ideal.span_singleton_le_iff_mem _).mpr hπQ)).symm⟩
    simpa using hπ.ne_zero
  choose! π hπ hQπ using hgen
  refine ⟨∏ Q ∈ hfin.toFinset, π Q, le_antisymm ?_ ?_⟩
  ·
    intro a ha
    rw [Ideal.mem_span_singleton]
    refine prod_dvd_of_forall_prime_dvd _ _ (fun Q hQ => hπ Q (hfin.mem_toFinset.mp hQ)) ?_ a ?_
    · intro Q hQ Q' hQ' hne hdvd
      have hQm := hfin.mem_toFinset.mp hQ
      have hQ'm := hfin.mem_toFinset.mp hQ'

      have hle : Q' ≤ Q := by
        rw [hQπ Q hQm, hQπ Q' hQ'm, Ideal.span_singleton_le_span_singleton]
        exact hdvd
      exact hne (le_antisymm (hQm.2 ⟨hQ'm.1.1, hQ'm.1.2⟩ hle) hle)
    · intro Q hQ
      have hQm := hfin.mem_toFinset.mp hQ
      have : a ∈ Q := hQm.1.2 ha
      rw [hQπ Q hQm] at this
      exact Ideal.mem_span_singleton.mp this
  ·
    rw [Ideal.span_singleton_le_iff_mem]
    refine hJrad ?_
    rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
    intro Q hQ
    have hQm : Q ∈ hfin.toFinset := hfin.mem_toFinset.mpr hQ
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem π hQm
    have hmem : π Q ∈ Q := (hQπ Q hQ).ge (Ideal.mem_span_singleton_self _)
    rw [hc]
    exact Ideal.mul_mem_right _ _ hmem

end UFD

section Geometry

variable {X : Scheme.{u}}

lemma exists_generator_of_notMem (Z : Closeds X) {x : X} (hxZ : x ∉ Z) :
    ∃ (U : X.affineOpens) (f : Γ(X, U)), x ∈ X.basicOpen f ∧
      ∃ g ∈ nonZeroDivisors Γ(X, X.affineBasicOpen f),
        (Scheme.IdealSheafData.vanishingIdeal Z).ideal (X.affineBasicOpen f) = Ideal.span {g} := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVZ⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (Z : Set X)ᶜ from hxZ) Z.isClosed.isOpen_compl
  refine ⟨⟨V, hV⟩, 1, by simpa using hxV, 1, one_mem _, ?_⟩
  let W : X.affineOpens := X.affineBasicOpen (1 : Γ(X, (⟨V, hV⟩ : X.affineOpens)))
  have hWV : (W : X.Opens) ≤ V := X.basicOpen_le _
  change (Scheme.IdealSheafData.vanishingIdeal Z).ideal W = _
  rw [Ideal.span_singleton_one, Scheme.IdealSheafData.vanishingIdeal_ideal, eq_top_iff]
  intro r _
  refine (PrimeSpectrum.mem_vanishingIdeal _ _).mpr fun P hP => ?_
  have hPV : W.2.fromSpec P ∈ (W : X.Opens) := W.2.range_fromSpec.le ⟨P, rfl⟩
  exact absurd hP (hVZ (hWV hPV))

theorem isInvertible_vanishingIdeal [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (Z : Closeds X) (hZ : Z ≠ ⊤)
    (hcodim : ∀ y ∈ Z, (∀ y' ∈ Z, y' ⤳ y → y' = y) → ringKrullDim (X.presheaf.stalk y) ≤ 1) :
    (Scheme.IdealSheafData.vanishingIdeal Z).IsInvertible := by
  classical
  intro x
  by_cases hxZ : x ∈ Z
  swap
  · exact exists_generator_of_notMem Z hxZ

  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let p : PrimeSpectrum Γ(X, V) := hV.primeIdealOf ⟨x, hxV⟩
  let : Algebra Γ(X, V) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxV⟩ : V)
  have hS : IsLocalization.AtPrime (X.presheaf.stalk x) p.asIdeal := hV.isLocalization_stalk ⟨x, hxV⟩
  have := hX x

  let 𝔞 : Ideal Γ(X, V) := (Scheme.IdealSheafData.vanishingIdeal Z).ideal ⟨V, hV⟩
  have h𝔞 : 𝔞 = PrimeSpectrum.vanishingIdeal (hV.fromSpec ⁻¹' (Z : Set X)) :=
    Scheme.IdealSheafData.vanishingIdeal_ideal Z ⟨V, hV⟩
  have ht : IsClosed (X := PrimeSpectrum Γ(X, V)) (hV.fromSpec ⁻¹' (Z : Set X)) :=
    Z.isClosed.preimage hV.fromSpec.continuous
  have hfs : ∀ P : PrimeSpectrum Γ(X, V), hV.fromSpec P ∈ Z ↔ 𝔞 ≤ P.asIdeal := by
    intro P
    constructor
    · intro hP r hr
      rw [h𝔞] at hr
      exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hr P hP
    · intro hP
      have hP' : P ∈ PrimeSpectrum.zeroLocus (𝔞 : Set Γ(X, V)) := hP
      rw [h𝔞, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure] at hP'
      exact ht.closure_subset hP'

  have h𝔞0 : 𝔞 ≠ ⊥ := by
    intro h0
    have hVZ : (V : Set X) ⊆ Z := by
      intro y hyV
      obtain ⟨P, rfl⟩ := hV.range_fromSpec.ge hyV
      exact (hfs P).mpr (h0 ▸ bot_le)
    have hZc : ((Z : Set X)ᶜ).Nonempty := by
      rw [Set.nonempty_compl]
      intro h
      exact hZ (SetLike.coe_injective (h.trans Closeds.coe_top.symm))
    obtain ⟨y, hyV, hyZ⟩ := nonempty_preirreducible_inter V.2 Z.isClosed.isOpen_compl ⟨x, hxV⟩ hZc
    exact hyZ (hVZ hyV)

  let J : Ideal (X.presheaf.stalk x) := 𝔞.map (algebraMap Γ(X, V) (X.presheaf.stalk x))
  have h𝔞rad : 𝔞.radical = 𝔞 :=
    Ideal.radical_eq_iff.mpr (h𝔞 ▸ PrimeSpectrum.isRadical_vanishingIdeal _)
  have hJrad : J.IsRadical := by
    intro r hr
    rwa [← IsLocalization.map_radical p.asIdeal.primeCompl (X.presheaf.stalk x) 𝔞, h𝔞rad] at hr
  have hinj : Function.Injective (algebraMap Γ(X, V) (X.presheaf.stalk x)) :=
    IsLocalization.injective (X.presheaf.stalk x) p.asIdeal.primeCompl_le_nonZeroDivisors
  have hJ0 : J ≠ ⊥ := fun h => h𝔞0 ((Ideal.map_eq_bot_iff_of_injective hinj).mp h)
  have hfin : J.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ J

  have hht : ∀ Q ∈ J.minimalPrimes, ∀ P : Ideal (X.presheaf.stalk x),
      P.IsPrime → P ≠ ⊥ → P ≤ Q → P = Q := by
    intro Q hQ P hP hP0 hPQ
    have hQp : Q.IsPrime := hQ.1.1

    let q : Ideal Γ(X, V) := Q.comap (algebraMap Γ(X, V) (X.presheaf.stalk x))
    have hq : q.IsPrime := Ideal.IsPrime.comap _
    have hQq : q.map (algebraMap Γ(X, V) (X.presheaf.stalk x)) = Q :=
      IsLocalization.map_under p.asIdeal.primeCompl _ Q
    have hdisj : Disjoint (p.asIdeal.primeCompl : Set Γ(X, V)) (q : Set Γ(X, V)) := by
      rw [Set.disjoint_left]
      intro m hm hmq
      exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.mp hmq)
        (IsLocalization.map_units (X.presheaf.stalk x) ⟨m, hm⟩))
    let y : X := hV.fromSpec ⟨q, hq⟩
    have hyV : y ∈ V := hV.range_fromSpec.le ⟨_, rfl⟩
    have h𝔞q : 𝔞 ≤ q := Ideal.map_le_iff_le_comap.mp hQ.1.2
    have hyZ : y ∈ Z := (hfs ⟨q, hq⟩).mpr h𝔞q

    have hymax : ∀ y' ∈ Z, y' ⤳ y → y' = y := by
      intro y' hy'Z hy'y
      have hy'V : y' ∈ V := hy'y.mem_open V.2 hyV
      let P' := hV.primeIdealOf ⟨y', hy'V⟩
      have hfP' : hV.fromSpec P' = y' := hV.fromSpec_primeIdealOf ⟨y', hy'V⟩
      have hspec : P' ⤳ (⟨q, hq⟩ : PrimeSpectrum Γ(X, V)) :=
        hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp (by rw [hfP']; exact hy'y)
      have hle : P'.asIdeal ≤ q := (PrimeSpectrum.le_iff_specializes P' ⟨q, hq⟩).mpr hspec
      have h𝔞P' : 𝔞 ≤ P'.asIdeal := (hfs P').mp (by rw [hfP']; exact hy'Z)
      have hdisj' : Disjoint (p.asIdeal.primeCompl : Set Γ(X, V)) (P'.asIdeal : Set Γ(X, V)) :=
        hdisj.mono_right (SetLike.coe_subset_coe.mpr hle)
      have hQ'p : (P'.asIdeal.map (algebraMap Γ(X, V) (X.presheaf.stalk x))).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint _ _ P'.asIdeal P'.2 hdisj'
      have hJQ' : J ≤ P'.asIdeal.map (algebraMap Γ(X, V) (X.presheaf.stalk x)) := Ideal.map_mono h𝔞P'
      have hQ'Q : P'.asIdeal.map (algebraMap Γ(X, V) (X.presheaf.stalk x)) ≤ Q :=
        hQq ▸ Ideal.map_mono hle
      have hQQ' : Q ≤ P'.asIdeal.map (algebraMap Γ(X, V) (X.presheaf.stalk x)) :=
        hQ.2 ⟨hQ'p, hJQ'⟩ hQ'Q
      have heq : P'.asIdeal = q := by
        have h1 := IsLocalization.under_map_of_isPrime_disjoint p.asIdeal.primeCompl
          (X.presheaf.stalk x) P'.2 hdisj'
        rw [le_antisymm hQ'Q hQQ'] at h1
        exact h1.symm
      have : P' = ⟨q, hq⟩ := PrimeSpectrum.ext heq
      rw [← hfP', this]

    have hdim : Ring.KrullDimLE 1 (X.presheaf.stalk y) := Ring.krullDimLE_iff.mpr (hcodim y hyZ hymax)
    let : Algebra Γ(X, V) (X.presheaf.stalk y) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hyV⟩ : V)
    have hy : IsLocalization.AtPrime (X.presheaf.stalk y) q := hV.isLocalization_stalk' ⟨q, hq⟩ hyV

    let r : Ideal Γ(X, V) := P.comap (algebraMap Γ(X, V) (X.presheaf.stalk x))
    have hr : r.IsPrime := hP.comap _
    have hPr : r.map (algebraMap Γ(X, V) (X.presheaf.stalk x)) = P :=
      IsLocalization.map_under p.asIdeal.primeCompl _ P
    have hrq : r ≤ q := Ideal.comap_mono hPQ
    have hr0 : r ≠ ⊥ := by
      intro h
      apply hP0
      rw [← hPr, h, Ideal.map_bot]
    have hdisjq : Disjoint (q.primeCompl : Set Γ(X, V)) (r : Set Γ(X, V)) := by
      rw [Set.disjoint_left]
      intro m hm hmr
      exact hm (hrq hmr)
    have hP₂ : (r.map (algebraMap Γ(X, V) (X.presheaf.stalk y))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl _ r hr hdisjq
    have hinj₂ : Function.Injective (algebraMap Γ(X, V) (X.presheaf.stalk y)) :=
      IsLocalization.injective (X.presheaf.stalk y) q.primeCompl_le_nonZeroDivisors
    have hP₂0 : r.map (algebraMap Γ(X, V) (X.presheaf.stalk y)) ≠ ⊥ := by
      rw [Ne, Ideal.map_eq_bot_iff_of_injective hinj₂]
      exact hr0
    have hP₂max : (r.map (algebraMap Γ(X, V) (X.presheaf.stalk y))).IsMaximal :=
      (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim) _ hP₂0 hP₂
    have hP₂eq : r.map (algebraMap Γ(X, V) (X.presheaf.stalk y)) =
        q.map (algebraMap Γ(X, V) (X.presheaf.stalk y)) := by
      rw [IsLocalization.AtPrime.map_eq_maximalIdeal q (X.presheaf.stalk y)]
      exact IsLocalRing.eq_maximalIdeal hP₂max
    have hrq' : r = q := by
      have h1 := IsLocalization.under_map_of_isPrime_disjoint q.primeCompl (X.presheaf.stalk y) hr hdisjq
      have h2 := IsLocalization.under_map_of_isPrime_disjoint q.primeCompl (X.presheaf.stalk y) hq
        (by rw [Set.disjoint_left]; exact fun m hm hmq => hm hmq)
      rw [hP₂eq] at h1
      exact h1.symm.trans h2
    rw [← hPr, ← hQq, hrq']

  obtain ⟨γ, hγ⟩ := exists_eq_span_singleton_of_radical J hJ0 hJrad hfin hht
  obtain ⟨⟨g, u⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl γ
  have hJg : J = Ideal.span {algebraMap Γ(X, V) (X.presheaf.stalk x) g} := by
    rw [hγ, ← IsLocalization.mk'_spec (X.presheaf.stalk x) g u,
      Ideal.span_singleton_mul_right_unit (IsLocalization.map_units _ u)]
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hJ0
    rw [hJg, map_zero, Ideal.span_singleton_eq_bot]

  obtain ⟨f, hfp, h1, h2⟩ :=
    exists_notMem_mul_mem p.asIdeal (X.presheaf.stalk x) 𝔞 (IsNoetherian.noetherian 𝔞) g hJg
  have hf0 : f ≠ 0 := fun h => hfp (h ▸ p.asIdeal.zero_mem)
  have hxf : x ∈ X.basicOpen f := by
    rw [X.mem_basicOpen f x hxV]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) p.asIdeal f).mpr hfp
  have : Nonempty (X.basicOpen f) := ⟨⟨x, hxf⟩⟩
  have : Nonempty ((X.affineBasicOpen (U := ⟨V, hV⟩) f : X.affineOpens) : X.Opens) :=
    ⟨⟨x, show x ∈ X.basicOpen f from hxf⟩⟩
  have hloc := hV.isLocalization_basicOpen f
  have hinjf : Function.Injective (algebraMap Γ(X, V) Γ(X, X.basicOpen f)) :=
    IsLocalization.injective Γ(X, X.basicOpen f) (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  refine ⟨⟨V, hV⟩, f, hxf, algebraMap Γ(X, V) Γ(X, X.basicOpen f) g, ?_, ?_⟩
  · exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ hinjf).mpr hg0)
  · rw [← (Scheme.IdealSheafData.vanishingIdeal Z).map_ideal_basicOpen ⟨V, hV⟩ f]
    exact map_eq_span_of_away h1 h2 Γ(X, X.basicOpen f)

end Geometry

end WeilDivisorCartier

namespace AffineComplementCartier

variable {X : Scheme.{u}}

lemma pullbackSection_zero {X' : Scheme.{u}} (F : X' ⟶ X) (M : X.Modules) :
    Scheme.Modules.pullbackSection F (0 : 𝟙_ X.Modules ⟶ M) = 0 := by
  have h : (Scheme.Modules.pullback F).map (0 : (𝟙_ X.Modules) ⟶ M) = 0 := Functor.map_zero _ _ _
  exact (congrArg ((Scheme.Modules.pullbackUnitIso F).inv ≫ ·) h).trans comp_zero

lemma isSeparated_of_isSeparated_over (k : Type u) [Field k] (t : X ⟶ Spec (CommRingCat.of k))
    [IsSeparated t] : X.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← terminal.comp_from t]
  infer_instance

lemma isRegularRing_stalk (k : Type u) [Field k] (t : X ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (x : X) : IsRegularRing (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian t
  rw [isRegularRing_iff]
  intro P hP

  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let R := Γ(X, V)
  let S := X.presheaf.stalk x
  let : Algebra R S := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxV⟩ : V)
  have hS : IsLocalization.AtPrime S (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := hV.isLocalization_stalk ⟨x, hxV⟩
  let T := Localization.AtPrime P
  have : IsScalarTower R S T := inferInstance
  let q : Ideal R := P.comap (algebraMap R S)
  have hq : q.IsPrime := Ideal.IsPrime.comap _
  have hT : IsLocalization.AtPrime T q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl (S := S) T P

  let y : X := hV.fromSpec ⟨q, hq⟩
  have hyV : y ∈ V := hV.range_fromSpec.le ⟨_, rfl⟩
  let : Algebra R (X.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hyV⟩ : V)
  have hy : IsLocalization.AtPrime (X.presheaf.stalk y) q := hV.isLocalization_stalk' ⟨q, hq⟩ hyV
  let e : T ≃ₐ[R] X.presheaf.stalk y := IsLocalization.algEquiv q.primeCompl T (X.presheaf.stalk y)
  have hreg : IsRegularLocalRing (X.presheaf.stalk y) := Smooth.isRegularLocalRing_stalk (f := t) y
  exact IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv

lemma uniqueFactorizationMonoid_stalk (k : Type u) [Field k] (t : X ⟶ Spec (CommRingCat.of k))
    [Smooth t] [IsIntegral X] (x : X) : UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  have := isRegularRing_stalk k t x
  exact IsRegularRing.uniqueFactorizationMonoid_of_isLocalRing (X.presheaf.stalk x)

lemma ringKrullDim_stalk_le_one_of_notMem [IsIntegral X] [IsLocallyNoetherian X] [X.IsSeparated]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.Opens) (hU : IsAffineOpen U) (hUne : (U : Set X).Nonempty) {y : X} (hy : y ∉ U)
    (hmax : ∀ y' : X, y' ∉ U → y' ⤳ y → y' = y) :
    ringKrullDim (X.presheaf.stalk y) ≤ 1 := by
  have : IsAffine U := hU
  have hUd : Dense (U : Set X) := U.2.dense hUne
  let f₀ : X.PartialMap U := ⟨U, hUd, 𝟙 _⟩

  have hdom : ∀ x ∈ f₀.toRationalMap.domain, x ∈ U := by
    intro x hx
    obtain ⟨g, hxg, hg⟩ := Scheme.RationalMap.mem_domain.mp hx
    obtain ⟨W, hW, hWl, hWr, e⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hg
    have key : g.hom ≫ U.ι = g.domain.ι := by
      have : IsDominant (X.homOfLE hWl) := AlgebraicGeometry.Opens.isDominant_homOfLE hW _
      refine ext_of_isDominant (X.homOfLE hWl) ?_
      simp only [Scheme.PartialMap.restrict_hom] at e
      rw [reassoc_of% e]
      simp [f₀]
    have hx' : (g.hom ≫ U.ι) ⟨x, hxg⟩ ∈ U := by
      rw [Scheme.Hom.comp_apply]
      exact (g.hom ⟨x, hxg⟩).2
    rw [key] at hx'
    simpa using hx'
  obtain ⟨z, hz, hzy, hdim⟩ :=
    Scheme.RationalMap.exists_specializes_ringKrullDim_le_one_of_not_mem_domain hX f₀.toRationalMap
      y (fun h => hy (hdom y h))
  obtain rfl : z = y := hmax z (fun h => hz (f₀.le_domain_toRationalMap h)) hzy
  exact hdim

end AffineComplementCartier

open AffineComplementCartier in
theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_isInvertible_pullbackSection_eq_zero_iff_notMem_of_isAffineOpen
    (k : Type u) [Field k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [IsSeparated t] [IsIntegral X] [Smooth t] (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ (L : X.Modules) (_ : Scheme.Modules.IsInvertible L) (θ : 𝟙_ X.Modules ⟶ L),
      ∀ (K : Type u) [Field K] (z : Spec (CommRingCat.of K) ⟶ X),
        Scheme.Modules.pullbackSection z θ = 0 ↔ z (IsLocalRing.closedPoint K) ∉ U := by
  by_cases hU0 : U = ⊥
  ·
    subst hU0
    exact ⟨𝟙_ X.Modules, Scheme.Modules.isInvertible_unit X, 0, fun K _ z =>
      ⟨fun _ h => h, fun _ => pullbackSection_zero z _⟩⟩

  have hUne : (U : Set X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    exact fun h => hU0 (TopologicalSpace.Opens.ext (by simpa using h))
  let Z : TopologicalSpace.Closeds X := ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩
  have hZ : Z ≠ ⊤ := by
    intro h
    obtain ⟨x, hx⟩ := hUne
    have : x ∈ (Z : Set X) := by rw [h]; trivial
    exact this hx
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian t
  have : X.IsSeparated := isSeparated_of_isSeparated_over k t
  have hUFD : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) :=
    uniqueFactorizationMonoid_stalk k t

  have hcodim : ∀ y ∈ Z, (∀ y' ∈ Z, y' ⤳ y → y' = y) → ringKrullDim (X.presheaf.stalk y) ≤ 1 := by
    intro y hy hmax
    exact ringKrullDim_stalk_le_one_of_notMem (fun x => have := hUFD x; inferInstance) U hU hUne
      (fun h => hy h) (fun y' h h' => hmax y' h h')

  have hI : (Scheme.IdealSheafData.vanishingIdeal Z).IsInvertible :=
    WeilDivisorCartier.isInvertible_vanishingIdeal hUFD Z hZ hcodim

  refine ⟨(Scheme.IdealSheafData.vanishingIdeal Z).invModule, hI.isInvertible_invModule,
    (Scheme.IdealSheafData.vanishingIdeal Z).invModuleSection, fun K _ z => ?_⟩
  rw [Scheme.Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support hI.isInvertible_invModule,
    hI.zeroSchemeIdeal_invModuleSection, ← SetLike.mem_coe,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl
end S_AlgebraicGeometry_Scheme_Modules_exists_isInvertible_pullbackSection_eq_zero_iff_notMem_of_isAffineOpen
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_finite_setOf_forall_mem_iff_mul_mem_of_isClosed_of_compl_subset_of_isAffineOpen


universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

open scoped CategoryTheory.MonObj

noncomputable section

namespace ClosedSetStabilizerFinite

variable {k : Type u} [Field k] {X : Scheme.{u}} {t : X ⟶ Spec (CommRingCat.of k)}

def pt (z : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) : X := z.left (IsLocalRing.closedPoint k)

lemma left_comp (z : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) : (z.left : Spec (CommRingCat.of k) ⟶ X) ≫ t = 𝟙 _ := Over.w z

lemma pt_injective [LocallyOfFiniteType t] [IsAlgClosed k] : Function.Injective (pt (t := t)) :=
  fun z z' h => Over.OverMorphism.ext
    (ext_of_apply_closedPoint_eq (X := X) (f := z.left) (g := z'.left) t (left_comp z)
      (left_comp z') h)

lemma exists_pt_eq [LocallyOfFiniteType t] [IsAlgClosed k] {y : X} (hy : IsClosed ({y} : Set X)) :
    ∃ z : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t, pt z = y :=
  ⟨Over.homMk (pointOfClosedPoint (X := X) t y hy) (by simp), pointOfClosedPoint_apply t y hy _⟩

section Grp

variable [GrpObj (Over.mk t)]

def lmul (z : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) : Over.mk t ⟶ Over.mk t :=
  (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ z) * 𝟙 (Over.mk t)

lemma comp_lmul (x z : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) : x ≫ lmul z = z * x := by
  have h1 : CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ≫ z = z := by
    rw [show CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (CommRingCat.of k)))) = 𝟙 _ from
      Subsingleton.elim _ _]
    exact Category.id_comp z
  rw [lmul, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    CartesianMonoidalCategory.comp_toUnit, h1]

lemma pt_mul (z x : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) : pt (z * x) = (lmul z).left (pt x) := by
  rw [← comp_lmul]
  rfl

def invLeft (t : X ⟶ Spec (CommRingCat.of k)) [GrpObj (Over.mk t)] : X ⟶ X :=
  (ι[Over.mk t]).left

lemma pt_inv (x : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) : pt x⁻¹ = invLeft t (pt x) := by
  rw [Hom.inv_def]
  rfl

def GroupAuxiliarySubset (t : X ⟶ Spec (CommRingCat.of k)) [GrpObj (Over.mk t)] (Z : Set X) : Set X :=
  ⋂ z ∈ {z : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t | pt z ∈ Z}, ((lmul z).left : X ⟶ X) ⁻¹' Z

lemma isClosed_GroupAuxiliarySubset {Z : Set X} (hZ : IsClosed Z) : IsClosed (GroupAuxiliarySubset t Z) :=
  isClosed_biInter fun z _ => hZ.preimage (lmul z).left.continuous

lemma mem_GroupAuxiliarySubset_iff {Z : Set X} (x : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) :
    pt x ∈ GroupAuxiliarySubset t Z ↔ ∀ z : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t, pt z ∈ Z → pt (z * x) ∈ Z := by
  simp only [GroupAuxiliarySubset, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage, pt_mul]

def C (t : X ⟶ Spec (CommRingCat.of k)) [GrpObj (Over.mk t)] (Z : Set X) : Set X :=
  GroupAuxiliarySubset t Z ∩ (invLeft t) ⁻¹' GroupAuxiliarySubset t Z

lemma isClosed_C {Z : Set X} (hZ : IsClosed Z) : IsClosed (C t Z) :=
  (isClosed_GroupAuxiliarySubset hZ).inter ((isClosed_GroupAuxiliarySubset hZ).preimage (invLeft t).continuous)

lemma mem_stab_iff {Z : Set X} (x : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) :
    (∀ z : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t, pt z ∈ Z ↔ pt (z * x) ∈ Z) ↔ pt x ∈ C t Z := by
  rw [C, Set.mem_inter_iff, Set.mem_preimage, ← pt_inv, mem_GroupAuxiliarySubset_iff, mem_GroupAuxiliarySubset_iff]
  constructor
  · intro h
    refine ⟨fun z hz => (h z).1 hz, fun z hz => ?_⟩
    have := (h (z * x⁻¹)).2
    rw [inv_mul_cancel_right] at this
    exact this hz
  · rintro ⟨h₁, h₂⟩ z
    refine ⟨h₁ z, fun hz => ?_⟩
    have := h₂ (z * x) hz
    rwa [mul_inv_cancel_right] at this

end Grp

variable (t) in

lemma finite_of_isClosed_of_subset_affineOpen [IsProper t] {C : Set X} (hC : IsClosed C)
    {U : X.Opens} (hU : IsAffineOpen U) (hCU : C ⊆ U) : C.Finite := by

  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ⟨C, hC⟩
  have hrange : Set.range I.subschemeι = C := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal ⟨C, hC⟩

  have htop : I.subschemeι ⁻¹ᵁ U = ⊤ := by
    ext y
    simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe,
      TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    exact hCU (hrange ▸ Set.mem_range_self y)
  have hAff : IsAffine I.subscheme := by
    have h1 : IsAffineOpen (I.subschemeι ⁻¹ᵁ U) := hU.preimage I.subschemeι
    rw [htop] at h1
    have : IsAffine (⊤ : I.subscheme.Opens) := h1
    exact IsAffine.of_isIso I.subscheme.topIso.inv

  have hfin : IsFinite (I.subschemeι ≫ t) := by
    rw [IsFinite.iff_isProper_and_isAffineHom]
    exact ⟨inferInstance, isAffineHom_of_isAffine _⟩

  have huniv : (Set.univ : Set I.subscheme).Finite := by
    have := (I.subschemeι ≫ t).finite_preimage_singleton (IsLocalRing.closedPoint k)
    refine this.subset fun y _ => ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact Subsingleton.elim _ _
  rw [← hrange, ← Set.image_univ]
  exact huniv.image _

theorem main [IsAlgClosed k] [IsProper t] [GrpObj (Over.mk t)] (Z : Set X) (hZ : IsClosed Z) (U : X.Opens)
    (hU : IsAffineOpen U) (hZU : Zᶜ ⊆ U) (he : pt (1 : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) ∉ Z) :
    Set.Finite {x : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t | ∀ z : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t, pt z ∈ Z ↔ pt (z * x) ∈ Z} := by
  have hJ : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace t

  have hS : {x : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t | ∀ z : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t, pt z ∈ Z ↔ pt (z * x) ∈ Z} = pt ⁻¹' C t Z := by
    ext x
    exact mem_stab_iff x
  rw [hS]

  have hCZ : C t Z ⊆ U := by
    intro y hy
    by_contra hyU
    have hyZ : y ∈ Z := by
      by_contra hyZ
      exact hyU (hZU hyZ)
    have hcl : IsClosed (C t Z ∩ Z) := (isClosed_C hZ).inter hZ
    have hne : (C t Z ∩ Z ∩ closedPoints X).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have := JacobsonSpace.closure_inter_closedPoints_eq_closure hcl.isLocallyClosed
      rw [hemp, closure_empty, hcl.closure_eq] at this
      exact (this ▸ (Set.mem_empty_iff_false y)).mp ⟨hy, hyZ⟩
    obtain ⟨y₀, ⟨hy₀C, hy₀Z⟩, hy₀cl⟩ := hne
    obtain ⟨z₀, rfl⟩ := exists_pt_eq (t := t) (mem_closedPoints_iff.mp hy₀cl)
    have hst := (mem_stab_iff z₀).2 hy₀C 1
    rw [one_mul] at hst
    exact he (hst.2 hy₀Z)
  have hCfin : (C t Z).Finite := finite_of_isClosed_of_subset_affineOpen t (isClosed_C hZ) hU hCZ
  exact hCfin.preimage pt_injective.injOn

end ClosedSetStabilizerFinite

end

theorem _root_.AlgebraicGeometry.Scheme.finite_setOf_forall_mem_iff_mul_mem_of_isClosed_of_compl_subset_of_isAffineOpen
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [IsProper t] [GrpObj (Over.mk t)]
    (Z : Set X) (hZ : IsClosed Z) (U : X.Opens) (hU : IsAffineOpen U) (hZU : Zᶜ ⊆ (U : Set X))
    (he : (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t).left (IsLocalRing.closedPoint k) ∉ Z) :
    Set.Finite {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t |
      ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
        z.left (IsLocalRing.closedPoint k) ∈ Z ↔ (z * x).left (IsLocalRing.closedPoint k) ∈ Z} :=
  ClosedSetStabilizerFinite.main Z hZ U hU hZU he
end S_AlgebraicGeometry_Scheme_finite_setOf_forall_mem_iff_mul_mem_of_isClosed_of_compl_subset_of_isAffineOpen
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_isInvertible_hom_ne_zero_finite_setOf_stabilizer


universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_isInvertible_hom_ne_zero_finite_setOf_stabilizer
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [IsProper t] [IsIntegral X] [GrpObj (Over.mk t)] (hsm : Smooth t) :
    ∃ (L : X.Modules) (_ : Scheme.Modules.IsInvertible L) (θ : 𝟙_ X.Modules ⟶ L), θ ≠ 0 ∧
      Set.Finite {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t |
        ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
          Scheme.Modules.pullbackSection z.left θ = 0 ↔ Scheme.Modules.pullbackSection (z * x).left θ = 0} := by

  set e : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t := 1 with he_def
  obtain ⟨_, ⟨U, hU, rfl⟩, heU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((e.left : Spec (CommRingCat.of k) ⟶ X) (IsLocalRing.closedPoint k))) isOpen_univ

  obtain ⟨L, hL, θ, hθ⟩ :=
    Scheme.Modules.exists_isInvertible_pullbackSection_eq_zero_iff_notMem_of_isAffineOpen k t U hU
  refine ⟨L, hL, θ, ?_, ?_⟩
  ·
    rintro rfl
    exact ((hθ k e.left).1 (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_isInvertible_pullbackSection_eq_zero_iff_notMem_of_isAffineOpen.AffineComplementCartier.pullbackSection_zero _ L)) heU
  ·
    have hfin :=
      Scheme.finite_setOf_forall_mem_iff_mul_mem_of_isClosed_of_compl_subset_of_isAffineOpen k t
        ((U : Set X)ᶜ) U.isOpen.isClosed_compl U hU (by rw [compl_compl]) (fun h => h heU)
    have hset : {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t |
        ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
          Scheme.Modules.pullbackSection z.left θ = 0 ↔
            Scheme.Modules.pullbackSection (z * x).left θ = 0} =
        {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t |
          ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
            z.left (IsLocalRing.closedPoint k) ∈ (U : Set X)ᶜ ↔
              (z * x).left (IsLocalRing.closedPoint k) ∈ (U : Set X)ᶜ} := by
      ext x
      refine forall_congr' fun z => ?_
      exact iff_congr (hθ k z.left) (hθ k (z * x).left)
    rw [hset]
    exact hfin
end S_AlgebraicGeometry_Scheme_Modules_exists_isInvertible_hom_ne_zero_finite_setOf_stabilizer
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Hom_exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt


universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace NonIsolatedPointIrreducibleClosed

end NonIsolatedPointIrreducibleClosed

open NonIsolatedPointIrreducibleClosed in

theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X) (hx : ¬ f.QuasiFiniteAt x) :
    ∃ Z : Set X, IsClosed Z ∧ IsIrreducible Z ∧ x ∈ Z ∧ Z ≠ {x} ∧
      Z ⊆ f.base ⁻¹' closure {f.base x} :=
  _root_.AlgebraicGeometry.Scheme.Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2 f x hx
end S_AlgebraicGeometry_Scheme_Hom_exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Scheme.subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k)) [IsProper t]
    (Z : Set X) (hZ : IsClosed Z) (hZ' : IsIrreducible Z) (U : X.Opens) (hZU : Z ⊆ U) (g : Γ(X, U)) :
    Z ⊆ X.basicOpen g ∨ Disjoint Z (X.basicOpen g) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_subset_support_zeroSchemeIdeal_or_disjoint


universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ZeroSchemeSupportDichotomy

p2m_open "AlgebraicGeometry.Scheme.Modules"

variable {X : Scheme.{u}} {M : X.Modules}

end ZeroSchemeSupportDichotomy

open ZeroSchemeSupportDichotomy _root_.AlgebraicGeometry.Scheme.Modules in

theorem _root_.AlgebraicGeometry.Scheme.Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k)) [IsProper t]
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) {N : ℕ} (𝔓 : M.ProjPresentation t N)
    (Z : Set X) (hZ : IsClosed Z) (hZ' : IsIrreducible Z)
    (y : Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)) (hy : IsClosed ({y} : Set _))
    (hZy : Z ⊆ 𝔓.toProj.base ⁻¹' {y}) (s : 𝟙_ X.Modules ⟶ M) :
    Z ⊆ (Scheme.Modules.zeroSchemeIdeal s).support ∨ Disjoint Z (Scheme.Modules.zeroSchemeIdeal s).support :=
  _root_.AlgebraicGeometry.Scheme.Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2 k t M hM 𝔓 Z hZ hZ' y hy hZy s
end S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_subset_support_zeroSchemeIdeal_or_disjoint
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint


universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint.AlgebraicGeometry"

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Surjective LocallyOfFiniteType Spec IsIntegral Scheme LocallyOfFiniteType.jacobsonSpace"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "forget mk"
namespace TranslateCore
p2m_open "AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {k : Type u} [Field k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
  [GrpObj (Over.mk t)]

variable {t}

attribute [local instance] FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2.AlgebraicGeometry.Scheme.TranslateCore.isIso_T

attribute [local instance] FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2.AlgebraicGeometry.Scheme.TranslateCore.isIso_S

end AlgebraicGeometry.Scheme.TranslateCore
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint.AlgebraicGeometry.Scheme.TranslateCore"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint.AlgebraicGeometry.Scheme"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint.AlgebraicGeometry"

open FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2 (AlgebraicGeometry.Scheme.TranslateCore.main)
theorem _root_.AlgebraicGeometry.Scheme.forall_mem_iff_of_subset_union_preimage_or_disjoint
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType t] [IsIntegral X] [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (D : Set X) (hD : IsClosed D) (hD' : D ≠ Set.univ) (Z : Set X) (hZ : IsClosed Z) (hZ' : IsIrreducible Z)
    (h : ∀ a b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
      Z ⊆ ((𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ a)).left.base ⁻¹' D ∪
            (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ b)).left.base ⁻¹' D ∪
            (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (a * b)⁻¹)).left.base ⁻¹' D) ∨
      Disjoint Z ((𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ a)).left.base ⁻¹' D ∪
            (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ b)).left.base ⁻¹' D ∪
            (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (a * b)⁻¹)).left.base ⁻¹' D))
    (z z' : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t)
    (hz : z.left.base (IsLocalRing.closedPoint k) ∈ Z) (hz' : z'.left.base (IsLocalRing.closedPoint k) ∈ Z)
    (d : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    d.left.base (IsLocalRing.closedPoint k) ∈ D ↔ (d * (z⁻¹ * z')).left.base (IsLocalRing.closedPoint k) ∈ D :=
  AlgebraicGeometry.Scheme.TranslateCore.main D hD hD' Z hZ hZ' h z z' hz hz' d
end S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff


universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace FiniteStabiliserSketch

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))

end FiniteStabiliserSketch

open FiniteStabiliserSketch in
theorem _root_.AlgebraicGeometry.Scheme.Modules.ProjPresentation.isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [IsProper t] [IsIntegral X] [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hsq : ∀ x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
      Nonempty (
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ x)).left).obj L ⊗
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ y)).left).obj L ≅
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (x * y))).left).obj L ⊗
        L))
    (θ : 𝟙_ X.Modules ⟶ L)
    (hK : Set.Finite {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t |
        ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
          Scheme.Modules.pullbackSection z.left θ = 0 ↔ Scheme.Modules.pullbackSection (z * x).left θ = 0})
    {N : ℕ} (𝔓 : (L.tensorPow 3).ProjPresentation t N) :
    IsFinite 𝔓.toProj :=
  _root_.AlgebraicGeometry.Scheme.Modules.ProjPresentation.isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2 k t L hL hsq θ hK 𝔓
end S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

section l3_solution
p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry TopologicalSpace"
open scoped CategoryTheory.MonObj

namespace L3Sol

variable {k : Type u} [Field k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k)) [GrpObj (Over.mk t)]

noncomputable abbrev T' (z : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) : X ⟶ X :=
  ((CartesianMonoidalCategory.toUnit (Over.mk t) ≫ z) * 𝟙 (Over.mk t)).left

theorem toUnit_comp_pt (x : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) :
    CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ≫ x = x :=
  _root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_isFrameOn_iSup_eq_top_of_iso_tensor_self_of_finrank_pos.L3Sol.toUnit_comp_pt t x

theorem comp_T (z x : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) :
    z ≫ (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ x)) = z * x := by
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, CartesianMonoidalCategory.comp_toUnit, toUnit_comp_pt]

theorem comp_T' (z x : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) :
    x ≫ ((CartesianMonoidalCategory.toUnit (Over.mk t) ≫ z) * 𝟙 (Over.mk t)) = z * x := by
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, CartesianMonoidalCategory.comp_toUnit, toUnit_comp_pt]

theorem pt_mul (z x : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) :
    (z * x).left.base (IsLocalRing.closedPoint k) = (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.T t x).base (z.left.base (IsLocalRing.closedPoint k)) := by
  rw [← comp_T t z x, Over.comp_left]
  rfl

theorem pt_mul' (z x : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) :
    (z * x).left.base (IsLocalRing.closedPoint k) = (T' t z).base (x.left.base (IsLocalRing.closedPoint k)) := by
  rw [← comp_T' t z x, Over.comp_left]
  rfl

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso_monoidalV2.L3Sol (invT)
theorem pt_inv (x : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) :
    (x⁻¹).left.base (IsLocalRing.closedPoint k) = (invT t).base (x.left.base (IsLocalRing.closedPoint k)) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_isFrameOn_iSup_eq_top_of_iso_tensor_self_of_finrank_pos.L3Sol.pt_inv t x

theorem T_inv_comp (x : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) :
    (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ x⁻¹)) ≫
      (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ x)) = 𝟙 (Over.mk t) := by
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, CartesianMonoidalCategory.comp_toUnit,
    mul_assoc, GrpObj.comp_inv, inv_mul_cancel, mul_one]

theorem T'_inv_comp (z : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) :
    ((CartesianMonoidalCategory.toUnit (Over.mk t) ≫ z⁻¹) * 𝟙 (Over.mk t)) ≫
      ((CartesianMonoidalCategory.toUnit (Over.mk t) ≫ z) * 𝟙 (Over.mk t)) = 𝟙 (Over.mk t) := by
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, CartesianMonoidalCategory.comp_toUnit,
    ← mul_assoc, GrpObj.comp_inv, mul_inv_cancel, one_mul]

theorem surjective_T (x : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) : Function.Surjective (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.T t x).base :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso_monoidalV2.L3Sol.surjective_T t x

theorem surjective_T' (z : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.FiniteStabiliserSketch.Pt t) : Function.Surjective (T' t z).base :=
  _root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_isFrameOn_iSup_eq_top_of_iso_tensor_self_of_finrank_pos.L3Sol.surjective_T' t z

end L3Sol

open L3Sol in
theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [IsProper t] [IsIntegral X] [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hsq : ∀ x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
      Nonempty (
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ x)).left).obj L ⊗
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ y)).left).obj L ≅
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (x * y))).left).obj L ⊗
        L))
    (θ : 𝟙_ X.Modules ⟶ L) (hθ : θ ≠ 0) :
    ∃ (N : ℕ) (σ : Fin (N + 1) → Γ(L.tensorPow 3, ⊤)) (U : Fin (N + 1) → X.Opens),
      iSup U = ⊤ ∧ ∀ i, Scheme.Modules.IsFrameOn (σ i) (U i) :=
  _root_.AlgebraicGeometry.Scheme.Modules.exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso_monoidalV2 k t L hL hsq θ hθ

end l3_solution
end S_AlgebraicGeometry_Scheme_Modules_exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso
end FermatProofs
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isInvertible_finiteBySections


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AbelianVarietyFiniteBySections

theorem geometricallyConnected_of_geometricallyIntegral {X Y : Scheme.{u}} (f : X ⟶ Y) [GeometricallyIntegral f] :
    GeometricallyConnected f :=
  _root_.FermatProofs.S_AlgebraicGeometry_Polarisation_finiteBySections_of_iso_tensorPow_three_of_finite_kernelPts_of_finrank_pos.QFAmple3Sol.geometricallyConnected_of_geometricallyIntegral f

theorem main (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (hA : AbelianSchemePropertyBundle K f) :
    ∃ 𝓛 : A.Modules, Scheme.Modules.IsInvertible 𝓛 ∧ 𝓛.FiniteBySections f := by
  have : IsProper f := hA.proper
  have : IsIntegral A := hA.isIntegral_of_field
  have : GeometricallyIntegral f := hA.geometricallyIntegral
  obtain ⟨G⟩ := hA.hasGroupLaw
  let : GrpObj (Over.mk f) := G.grpObjOverMk
  have : IsProper (Over.mk f : Over (Spec (CommRingCat.of K))).hom := ‹IsProper f›
  have : GeometricallyIntegral (Over.mk f : Over (Spec (CommRingCat.of K))).hom := ‹GeometricallyIntegral f›
  have : IsCommMonObj (Over.mk f) := isCommMonObj_of_isProper_of_geometricallyIntegral (Over.mk f)
  have hgc : GeometricallyConnected f := geometricallyConnected_of_geometricallyIntegral f

  obtain ⟨L, hL, θ, hθ, hfin⟩ :=
    Scheme.Modules.exists_isInvertible_hom_ne_zero_finite_setOf_stabilizer K f hA.smooth

  have hsq := fun x y =>
    Scheme.Modules.forall_nonempty_pullback_translate_tensor_iso K f hA.smooth hA.proper hgc L hL x y

  obtain ⟨N, σ, U, hU, hframe⟩ :=
    Scheme.Modules.exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso K f L hL hsq θ hθ
  obtain ⟨𝔓, -, -⟩ := Scheme.Modules.exists_projPresentation_of_iSup_eq_top f (L.tensorPow 3) N σ U hU
    (fun i V hV => hframe i le_top hV)

  have hF : IsFinite 𝔓.toProj :=
    Scheme.Modules.ProjPresentation.isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff K f L hL hsq θ
      hfin 𝔓
  exact ⟨L.tensorPow 3, AlgebraicGeometry.Scheme.Modules.IsInvertible.tensorPow hL 3, N, 𝔓, hF⟩

end AbelianVarietyFiniteBySections

end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isInvertible_finiteBySections
end FermatProofs
section


open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isInvertible_finiteBySections
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (hA : AbelianSchemePropertyBundle K f) :
    ∃ 𝓛 : A.Modules, Scheme.Modules.IsInvertible 𝓛 ∧ 𝓛.FiniteBySections f := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isInvertible_finiteBySections.AbelianVarietyFiniteBySections.main
end
