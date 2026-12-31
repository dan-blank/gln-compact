import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Reciprocity.RegularWeight.Algebra.Patching.ExtendingPoints
import Reciprocity.RegularWeight.Algebra.LiftingAlgebra.PointHeight
import Reciprocity.RegularWeight.Algebra.CompleteLocalRings.FiniteDomains
import Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Reciprocity.RegularWeight.Statements.WeightChange.EndPoint
section

namespace ChangeOfWeight.KrullDimension₂

noncomputable def liftAwayOfUnit {S R : Type} [CommRing S] [CommRing R] (d : S) (g : S →+* R) (hu : IsUnit (g d)) :
    Localization.Away d →+* R :=
  IsLocalization.Away.lift d hu

theorem liftAwayOfUnit_comp {S R : Type} [CommRing S] [CommRing R] (d : S) (g : S →+* R) (hu : IsUnit (g d)) :
    (liftAwayOfUnit d g hu).comp (algebraMap S (Localization.Away d)) = g :=
  IsLocalization.Away.lift_comp d hu

theorem inv_pow_eq {A S R : Type} [CommRing A] [CommRing S] [CommRing R] (c : A) (d : S)
    [Algebra (Localization.Away c) R] (g : S →+* R) (hu : IsUnit (g d))
    (hcd : algebraMap (Localization.Away c) R (algebraMap A _ c) = g d) (n : ℕ) :
    algebraMap (Localization.Away c) R (IsLocalization.mk' _ (1 : A) (⟨c ^ n, n, rfl⟩ : Submonoid.powers c)) =
      liftAwayOfUnit d g hu (IsLocalization.mk' _ (1 : S) (⟨d ^ n, n, rfl⟩ : Submonoid.powers d)) := by
  set u := algebraMap (Localization.Away c) R
    (IsLocalization.mk' _ (1 : A) (⟨c ^ n, n, rfl⟩ : Submonoid.powers c))
  set v := liftAwayOfUnit d g hu (IsLocalization.mk' _ (1 : S) (⟨d ^ n, n, rfl⟩ : Submonoid.powers d))
  have h1 : u * g d ^ n = 1 := by
    rw [← hcd, ← map_pow, ← map_pow, ← map_mul]
    have hs := IsLocalization.mk'_spec (Localization.Away c) (1 : A) (⟨c ^ n, n, rfl⟩ : Submonoid.powers c)
    rw [show ((⟨c ^ n, n, rfl⟩ : Submonoid.powers c) : A) = c ^ n from rfl] at hs
    rw [hs]
    simp
  have h2 : v * g d ^ n = 1 := by
    rw [← liftAwayOfUnit_comp d g hu, RingHom.comp_apply, ← map_pow, ← map_mul, ← map_pow]
    have hs := IsLocalization.mk'_spec (Localization.Away d) (1 : S) (⟨d ^ n, n, rfl⟩ : Submonoid.powers d)
    rw [show ((⟨d ^ n, n, rfl⟩ : Submonoid.powers d) : S) = d ^ n from rfl] at hs
    rw [hs]
    simp
  calc u = u * (v * g d ^ n) := by rw [h2, mul_one]
    _ = v * (u * g d ^ n) := by ring
    _ = v := by rw [h1, mul_one]

theorem isIntegral_liftAwayOfUnit {A S R : Type} [CommRing A] [CommRing S] [CommRing R] (c : A) (d : S)
    [Algebra (Localization.Away c) R] [Algebra.IsIntegral (Localization.Away c) R]
    (g : S →+* R) (hu : IsUnit (g d))
    (hcd : algebraMap (Localization.Away c) R (algebraMap A _ c) = g d)
    (hint : ∀ a : A, g.IsIntegralElem (algebraMap (Localization.Away c) R (algebraMap A _ a))) :
    @Algebra.IsIntegral (Localization.Away d) R _ _ (liftAwayOfUnit d g hu).toAlgebra := by
  let := (liftAwayOfUnit d g hu).toAlgebra
  let IC := integralClosure (Localization.Away d) R
  have hmem : ∀ t : Localization.Away c, algebraMap (Localization.Away c) R t ∈ IC := by
    intro t
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers c) t
    obtain ⟨n, hn⟩ := m.2
    have hm : m = ⟨c ^ n, n, rfl⟩ := Subtype.ext hn.symm
    show algebraMap _ R (IsLocalization.mk' (Localization.Away c) a m) ∈ IC
    rw [hm]
    rw [IsLocalization.mk'_eq_mul_mk'_one, map_mul]
    refine IC.mul_mem ?_ ?_
    · obtain ⟨f, hf, hev⟩ := hint a
      refine ⟨f.map (algebraMap S (Localization.Away d)), hf.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      convert hev
      exact liftAwayOfUnit_comp d g hu
    · rw [inv_pow_eq c d g hu hcd n]
      exact isIntegral_algebraMap
  refine ⟨fun r => ?_⟩
  obtain ⟨f, hf, hev⟩ := Algebra.IsIntegral.isIntegral (R := Localization.Away c) r
  let h : Localization.Away c →+* IC := (algebraMap (Localization.Away c) R).codRestrict IC hmem
  have hIr : IsIntegral IC r := ⟨f.map h, hf.map h, by rw [Polynomial.eval₂_map]; exact hev⟩
  exact isIntegral_trans r hIr

end ChangeOfWeight.KrullDimension₂
end
section

namespace ChangeOfWeight.KrullDimension₂

theorem series_quot {S : Type} [CommRing S] (t : Ideal S) (p : LTSeries (PrimeSpectrum (S ⧸ t))) :
    ∃ p' : LTSeries (PrimeSpectrum S), p'.length = p.length ∧
      p'.head.asIdeal = p.head.asIdeal.comap (Ideal.Quotient.mk t) ∧
      p'.last.asIdeal = p.last.asIdeal.comap (Ideal.Quotient.mk t) := by
  refine ⟨⟨p.length, fun i => ⟨(p i).asIdeal.comap (Ideal.Quotient.mk t), Ideal.comap_isPrime _ _⟩,
    fun i => ?_⟩, rfl, rfl, rfl⟩
  have h : p i.castSucc < p i.succ := p.step i
  refine lt_of_le_of_ne (Ideal.comap_mono h.le) fun e => h.ne ?_
  ext1
  have e' := congrArg (Ideal.map (Ideal.Quotient.mk t)) e
  rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at e'

theorem series_loc {S : Type} [CommRing S] (d : S) (p : LTSeries (PrimeSpectrum S))
    (hd : ∀ i, d ∉ (p i).asIdeal) :
    ∃ p' : LTSeries (PrimeSpectrum (Localization.Away d)), p'.length = p.length ∧
      p'.head.asIdeal = p.head.asIdeal.map (algebraMap S _) := by
  have hdis : ∀ i, Disjoint ((Submonoid.powers d : Submonoid S) : Set S) (p i).asIdeal := fun i =>
    (Ideal.disjoint_powers_iff_notMem_of_isPrime d).2 (hd i)
  refine ⟨⟨p.length, fun i => ⟨(p i).asIdeal.map (algebraMap S _),
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers d) _ _ (p i).2 (hdis i)⟩,
    fun i => ?_⟩, rfl, rfl⟩
  have h : p i.castSucc < p i.succ := p.step i
  refine lt_of_le_of_ne (Ideal.map_mono h.le) fun e => h.ne ?_
  ext1
  have e' := congrArg (Ideal.under S) e
  rwa [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers d) _ (p _).2 (hdis _),
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers d) _ (p _).2 (hdis _)] at e'

theorem len_le_dim {U V : Type} [CommRing U] [CommRing V] [Algebra U V] [Algebra.IsIntegral U V]
    (Q : Ideal V) [Q.IsPrime] (p : LTSeries (PrimeSpectrum U))
    (hp : Q.comap (algebraMap U V) ≤ p.head.asIdeal) :
    (p.length : WithBot ℕ∞) ≤ ringKrullDim (V ⧸ Q) := by
  obtain ⟨Q0, hQQ0, hQ0, hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.head.asIdeal Q hp
  have : Q0.LiesOver p.head.asIdeal := ⟨hc.symm⟩
  obtain ⟨L, hL, hh, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp p Q0
  have hmem : ∀ i, L i ∈ PrimeSpectrum.zeroLocus (R := V) Q := fun i => by
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    refine hQQ0.trans ?_
    have := L.head_le i
    rw [hh] at this
    exact this
  let L' : LTSeries (PrimeSpectrum.zeroLocus (R := V) Q) :=
    ⟨L.length, fun i => ⟨L i, hmem i⟩, fun i => L.step i⟩
  rw [ringKrullDim_quotient, ← hL]
  exact Order.LTSeries.length_le_krullDim L'

end ChangeOfWeight.KrullDimension₂
end
section

noncomputable section
namespace ChangeOfWeight.IntegralAwayDimension

theorem intAway {S' A₀ T : Type} [CommRing S'] [CommRing A₀] [IsDomain A₀] [CommRing T] (P : Ideal T) [P.IsPrime]
    (a : S' →+* T) (σ : S' →+* A₀) (j : A₀ →+* T ⧸ P) (hj : ∀ s, j (σ s) = Ideal.Quotient.mk P (a s))
    (hjinj : Function.Injective j) (l : ℕ) (hl : IsUnit (l : T)) (M : Type) [AddCommGroup M] [Module T M]
    (hfin : ∃ s : Finset M, ∀ x : M, ∃ (N : ℕ) (c : M → S'), ((l : T) ^ N) • x = ∑ y ∈ s, a (c y) • y)
    (hann : ∀ t : T, (∀ v : M, t • v = 0) → t ∈ P) :
    ∃ ψ : Localization.Away (l : A₀) →+* T ⧸ P, Function.Injective ψ ∧
      (∀ x, ψ (algebraMap A₀ _ x) = j x) ∧ ∀ t, ψ.IsIntegralElem t := by
  classical
  have hlA : IsUnit (j (l : A₀)) := by
    rw [map_natCast]; simpa using hl.map (Ideal.Quotient.mk P)
  let ψ : Localization.Away (l : A₀) →+* T ⧸ P := IsLocalization.Away.lift (l : A₀) hlA
  have hψ : ∀ x, ψ (algebraMap A₀ _ x) = j x := fun x => IsLocalization.Away.lift_eq _ hlA x
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (l : A₀)) x
    have h1 := congrArg ψ (IsLocalization.mk'_spec (Localization.Away (l : A₀)) b s)
    rw [map_mul, hx, zero_mul, hψ] at h1
    have hb : b = 0 := hjinj (by rw [← h1, map_zero])
    rw [hb]; exact IsLocalization.mk'_zero _
  have hlS : IsUnit (a (l : S')) := by rw [map_natCast]; exact hl
  let φ : Localization.Away (l : S') →+* T := IsLocalization.Away.lift (l : S') hlS
  have hφ : ∀ x, φ (algebraMap S' _ x) = a x := fun x => IsLocalization.Away.lift_eq _ hlS x
  have hlS' : IsUnit (((algebraMap A₀ (Localization.Away (l : A₀))).comp σ) (l : S')) := by
    rw [RingHom.comp_apply, map_natCast]
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (l : A₀)) (l : A₀)
  let σ'' : Localization.Away (l : S') →+* Localization.Away (l : A₀) := IsLocalization.Away.lift (l : S') hlS'
  have hcomp : ψ.comp σ'' = (Ideal.Quotient.mk P).comp φ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (l : S'))
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply]
    rw [IsLocalization.Away.lift_eq _ hlS' x, RingHom.comp_apply, hψ, hj, hφ]
  let _ : Algebra (Localization.Away (l : S')) T := φ.toAlgebra
  let _ : Module (Localization.Away (l : S')) M := Module.compHom M φ
  have _ : IsScalarTower (Localization.Away (l : S')) T M := ⟨fun r t v => by
      show (φ r * t) • v = φ r • (t • v)
      exact mul_smul _ _ _⟩
  have hfinM : Module.Finite (Localization.Away (l : S')) M := by
    obtain ⟨s, hs⟩ := hfin
    refine ⟨⟨s, eq_top_iff.2 fun x _ => ?_⟩⟩
    obtain ⟨N, c, hc⟩ := hs x
    have hu : IsUnit ((l : T) ^ N) := hl.pow N
    let r : M → Localization.Away (l : S') := fun y =>
      IsLocalization.mk' _ (c y) (⟨(l : S') ^ N, N, rfl⟩ : Submonoid.powers (l : S'))
    have hr : ∀ y, φ (r y) * (l : T) ^ N = a (c y) := fun y => by
      have := congrArg φ (IsLocalization.mk'_spec (Localization.Away (l : S')) (c y)
        (⟨(l : S') ^ N, N, rfl⟩ : Submonoid.powers (l : S')))
      rw [map_mul, hφ, hφ, map_pow, map_natCast] at this
      exact this
    have hx : x = ∑ y ∈ s, r y • y := by
      apply (hu.smul_left_cancel).1
      rw [hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      show a (c y) • y = (l : T) ^ N • (φ (r y) • y)
      rw [smul_smul, mul_comm, hr]
    rw [hx]
    exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span hy)
  refine ⟨ψ, hψinj, hψ, fun t => ?_⟩
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨p, hpm, hp⟩ := LinearMap.exists_monic_and_aeval_eq_zero (Localization.Away (l : S'))
    (Algebra.lsmul (Localization.Away (l : S')) (Localization.Away (l : S')) M t)
  rw [Polynomial.aeval_algHom_apply] at hp
  have hk : ∀ v : M, Polynomial.aeval t p • v = 0 := fun v => LinearMap.congr_fun hp v
  have hP := hann _ hk
  refine ⟨p.map σ'', hpm.map _, ?_⟩
  rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂]
  exact Ideal.Quotient.eq_zero_iff_mem.2 hP

end ChangeOfWeight.IntegralAwayDimension

end
end
section

namespace ChangeOfWeight.ComapDimensionBound

theorem comap_lt {T T₀ : Type} [CommRing T] [CommRing T₀] (I : Ideal T) (ι : T₀ →+* T)
    (hint : ((Ideal.Quotient.mk I).comp ι).IsIntegral) (Q Q' : Ideal T) [Q.IsPrime] (hIQ : I ≤ Q)
    (hlt : Q < Q') : Q.comap ι < Q'.comap ι := by
  obtain ⟨hle, x, hx', hx⟩ := SetLike.lt_iff_le_and_exists.mp hlt
  obtain ⟨p, hp, hpx⟩ := hint (Ideal.Quotient.mk I x)
  have hroot : p.eval₂ ι x ∈ Q := by
    apply hIQ
    rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂]
    exact hpx
  exact Ideal.comap_lt_comap_of_root_mem_sdiff hle ⟨hx', hx⟩ (Polynomial.map_monic_ne_zero hp) hroot

end ChangeOfWeight.ComapDimensionBound
end
section

namespace ChangeOfWeight.HeckePointOfKernel

theorem intMod {A' T M : Type} [CommRing A'] [CommRing T] [AddCommGroup M] [Module T M] (χ : A' →+* T)
    (P : Ideal T) (hann : ∀ x : T, (∀ v : M, x • v = 0) → x ∈ P) (s : Finset M)
    (hspan : ∀ x : M, ∃ c : M → A', x = ∑ y ∈ s, χ (c y) • y) :
    ((Ideal.Quotient.mk P).comp χ).IsIntegral := by
  let _ : Algebra A' T := χ.toAlgebra
  let _ : Module A' M := Module.compHom M χ
  have : IsScalarTower A' T M := ⟨fun a t v => by
    show (χ a * t) • v = χ a • (t • v)
    exact mul_smul _ _ _⟩
  have : Module.Finite A' M := by
    refine ⟨⟨s, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨c, hc⟩ := hspan x
    rw [hc]
    refine Submodule.sum_mem _ fun y hy => ?_
    exact Submodule.smul_mem _ (c y) (Submodule.subset_span hy)
  intro y
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, hm, hp⟩ := (Algebra.IsIntegral.isIntegral (R := A') (Algebra.lsmul A' A' M t))
  refine ⟨p, hm, ?_⟩
  have hc : algebraMap A' (Module.End A' M) = ((Algebra.lsmul A' A' M : T →ₐ[A'] Module.End A' M) : T →+* _).comp
      (algebraMap A' T) := by
    ext a v
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hc, show (Algebra.lsmul A' A' M) t = ((Algebra.lsmul A' A' M : T →ₐ[A'] Module.End A' M) : T →+* _) t from rfl,
    ← Polynomial.hom_eval₂] at hp
  have hmem : Polynomial.eval₂ χ t p ∈ P := by
    apply hann
    intro v
    have := LinearMap.congr_fun hp v
    exact this
  rw [← Polynomial.hom_eval₂]
  exact Ideal.Quotient.eq_zero_iff_mem.2 hmem

theorem exists_point_extension_of_isIntegral_quotient {A' T K : Type} [CommRing A'] [CommRing T] [Field K] [IsAlgClosed K] (P : Ideal T) (χ : A' →+* T)
    (hint : ((Ideal.Quotient.mk P).comp χ).IsIntegral) (z : A' →+* K)
    (hk : (⊥ : Ideal (T ⧸ P)).comap ((Ideal.Quotient.mk P).comp χ) ≤ RingHom.ker z) :
    ∃ z' : T →+* K, (∀ a, z' (χ a) = z a) ∧ P ≤ RingHom.ker z' := by
  obtain ⟨w, hw, -⟩ := NormFunctor.IntegralPointExtension.ext_pt _ hint z ⊥ hk
  refine ⟨w.comp (Ideal.Quotient.mk P), fun a => RingHom.congr_fun hw a, fun x hx => ?_⟩
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]

end ChangeOfWeight.HeckePointOfKernel
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 FramedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ker_max {A : CompleteNoetherianLocalAlgebra E} (z : OPt A) {a : A.R} (h : z a = 0) : a ∈ maximalIdeal A.R := by
  by_contra hn
  have hu : IsUnit a := by simpa using hn
  exact (hu.map z).ne_zero h

theorem dim_self {A : CompleteNoetherianLocalAlgebra E} : ringKrullDim A.R = quotientKrullDim A ⊥ :=
  (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A.R)).symm

end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 FramedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem exists_completeLocal_quotient (fd : FiniteDimensional ℚ_[l] E) (A' : CompleteNoetherianLocalAlgebra E) (PP : Type) [CommRing PP] [Algebra A'.R PP]
    [Algebra (OE E) PP] [IsScalarTower (OE E) A'.R PP] (𝔭 : Ideal PP) [h𝔭 : 𝔭.IsPrime]
    (hfin : Module.Finite A'.R (PP ⧸ 𝔭)) (hl : (l : PP) ∉ 𝔭) (ζ : PP →ₐ[OE E] OE E)
    (hζ : 𝔭 ≤ RingHom.ker ζ) :
    ∃ (B : CompleteNoetherianLocalAlgebra E) (cB : PP →ₐ[OE E] B.R) (z₀ : OPt B) (e : ℕ), IsDomain B.R ∧ Function.Surjective cB ∧
      RingHom.ker cB = 𝔭 ∧ z₀.comp cB = ζ ∧ quotientKrullDim B ⊥ = (e + 1 : ℕ) := by
  let C := PP ⧸ 𝔭
  let π : PP →ₐ[OE E] C := Ideal.Quotient.mkₐ (OE E) 𝔭
  let j : A'.R →ₐ[OE E] C := π.comp (IsScalarTower.toAlgHom (OE E) A'.R PP)
  have hj : (j : A'.R →+* C) = algebraMap A'.R C := rfl
  set 𝔮 := RingHom.ker (j : A'.R →+* C) with h𝔮
  have h𝔮p : 𝔮.IsPrime := RingHom.ker_isPrime _
  have hl𝔮 : (l : A'.R) ∉ 𝔮 := fun h => hl (by
    rw [RingHom.mem_ker, map_natCast] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 h)
  obtain ⟨e, φ, hφi, hφf, -, -⟩ := PolarisedDeformation.C.norm l E A' 𝔮 fd h𝔮p hl𝔮
  let jq : A'.R ⧸ 𝔮 →ₐ[OE E] C := Ideal.Quotient.liftₐ 𝔮 j fun a ha => ha
  have hjq : Function.Injective jq := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ha
  have hjf : (j : A'.R →+* C).Finite := by
    rw [hj, RingHom.finite_algebraMap]; exact hfin
  have hjqf : (jq : A'.R ⧸ 𝔮 →+* C).Finite :=
    RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk 𝔮) (g := (jq : A'.R ⧸ 𝔮 →+* C)) hjf
  let ψ : PS E e →ₐ[OE E] C := jq.comp φ
  have hC : IsDomain C := Ideal.Quotient.isDomain 𝔭
  let z : C →ₐ[OE E] OE E := Ideal.Quotient.liftₐ 𝔭 ζ fun a ha => hζ ha
  obtain ⟨B, u, hkd⟩ := FramedDeformation.DilatationStatements.finiteLocalCNL_holds l E e C ψ z fd (hjq.comp hφi) (hjqf.comp hφf)
  refine ⟨B, (u : C →ₐ[OE E] B.R).comp π, z.comp (u.symm : B.R →ₐ[OE E] C), e,
    u.symm.toRingEquiv.toMulEquiv.isDomain, u.surjective.comp Ideal.Quotient.mk_surjective, ?_, ?_, hkd⟩
  · ext p
    simp only [RingHom.mem_ker, AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [map_eq_zero_iff _ u.injective]
    exact Ideal.Quotient.eq_zero_iff_mem
  · refine AlgHom.ext fun p => ?_
    show z (u.symm (u (π p))) = ζ p
    rw [AlgEquiv.symm_apply_apply]
    rfl

end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem locEquiv {Tr PP : Type} [CommRing Tr] [CommRing PP] (α : PP →+* Tr) (P : Ideal Tr) [hP : P.IsPrime]
    (hlu : IsUnit (l : Tr)) (hsur : ∀ f : Tr, ∃ (g : PP) (n : ℕ), (l : Tr) ^ n * f - α g ∈ P)
    (B : CompleteNoetherianLocalAlgebra E) (cB : PP →+* B.R) (hcB : Function.Surjective cB) (hker : ∀ p, cB p = 0 ↔ α p ∈ P) :
    ∃ e : Localization.Away (l : B.R) ≃+* Tr ⧸ P,
      ∀ p, e (algebraMap B.R (Localization.Away (l : B.R)) (cB p)) = Ideal.Quotient.mk P (α p) := by
  have hk : RingHom.ker cB ≤ P.comap α := fun p hp => (hker p).1 hp
  let κ : B.R →+* Tr ⧸ P := (Ideal.quotientMap P α hk).comp
    (RingHom.quotientKerEquivOfSurjective hcB).symm.toRingHom
  have hκ : ∀ p, κ (cB p) = Ideal.Quotient.mk P (α p) := fun p => by
    simp only [κ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    have : (RingHom.quotientKerEquivOfSurjective hcB).symm (cB p) = Ideal.Quotient.mk _ p := by
      rw [RingEquiv.symm_apply_eq]; rfl
    rw [this, Ideal.quotientMap_mk]
  have hκi : Function.Injective κ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨p, rfl⟩ := hcB b
    rw [hκ, Ideal.Quotient.eq_zero_iff_mem] at hb
    exact (hker p).2 hb
  have hκl : IsUnit (κ (l : B.R)) := by
    rw [map_natCast]; simpa using hlu.map (Ideal.Quotient.mk P)
  let L := Localization.Away (l : B.R)
  let θ : L →+* Tr ⧸ P := IsLocalization.Away.lift (l : B.R) hκl
  have hθ : ∀ b, θ (algebraMap B.R L b) = κ b := fun b => IsLocalization.lift_eq _ _
  have hθi : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (l : B.R)) x
    have h1 := IsLocalization.mk'_spec L b s
    have h2 : κ b = 0 := by rw [← hθ, ← h1, map_mul, hx, zero_mul]
    have h3 : b = 0 := hκi (by rw [h2, map_zero])
    subst h3
    exact IsLocalization.mk'_zero _
  have hθs : Function.Surjective θ := by
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨g, n, hg⟩ := hsur f
    let s : Submonoid.powers (l : B.R) := ⟨(l : B.R) ^ n, n, rfl⟩
    refine ⟨IsLocalization.mk' L (cB g) s, ?_⟩
    have h1 := IsLocalization.mk'_spec L (cB g) s
    have hu : IsUnit (κ ((l : B.R) ^ n)) := by rw [map_pow]; exact hκl.pow n
    apply hu.mul_right_cancel
    have e1 : θ (IsLocalization.mk' L (cB g) s) * κ ((l : B.R) ^ n) = Ideal.Quotient.mk P (α g) := by
      rw [← hθ, ← map_mul, show ((l : B.R) ^ n) = (s : B.R) from rfl, h1, hθ, hκ]
    rw [e1, map_pow, map_natCast, ← map_natCast (Ideal.Quotient.mk P), ← map_pow, ← map_mul,
      Ideal.Quotient.eq]
    have := P.neg_mem_iff.2 hg
    rwa [neg_sub, mul_comm] at this
  refine ⟨RingEquiv.ofBijective θ ⟨hθi, hθs⟩, fun p => ?_⟩
  show θ _ = _
  rw [hθ, hκ]

end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace SaturatedIdeal

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def dilatationRelationIdeal {R : Type} [CommRing R] [Algebra (OE E) R] {n : ℕ} (ϖ : OE E) (c : ℕ) (x a : Fin n → R) :
    Ideal R :=
  Ideal.span (Set.range fun i => algebraMap (OE E) R ϖ ^ c * x i - a i)

def satI {R : Type} [CommRing R] (p : ℕ) (K : Ideal R) : Ideal R where
  carrier := {r | ∃ k : ℕ, (p : R) ^ k * r ∈ K}
  add_mem' := by
    rintro r s ⟨k, hk⟩ ⟨j, hj⟩
    refine ⟨k + j, ?_⟩
    have h1 := K.mul_mem_left ((p : R) ^ j) hk
    have h2 := K.mul_mem_left ((p : R) ^ k) hj
    have : (p : R) ^ (k + j) * (r + s) = (p : R) ^ j * ((p : R) ^ k * r) + (p : R) ^ k * ((p : R) ^ j * s) := by
      ring
    show (p : R) ^ (k + j) * (r + s) ∈ K
    rw [this]
    exact K.add_mem h1 h2
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro b r ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : (p : R) ^ k * (b • r) = b * ((p : R) ^ k * r) := by rw [smul_eq_mul]; ring
    show (p : R) ^ k * (b • r) ∈ K
    rw [this]
    exact K.mul_mem_left b hk

theorem le_sat {R : Type} [CommRing R] (p : ℕ) (K : Ideal R) : K ≤ satI p K :=
  fun r hr => ⟨0, by simpa using hr⟩

theorem mem_saturation_of_natCast_mul_mem {R : Type} [CommRing R] (p : ℕ) (K : Ideal R) {r : R} (h : (p : R) * r ∈ satI p K) :
    r ∈ satI p K := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rw [pow_succ, mul_assoc]; exact hk⟩

theorem eq_zero_of_natCast_pow_mul_eq_zero {B : Type} [CommRing B] (p : ℕ) (hB : ∀ r : B, (p : B) * r = 0 → r = 0) (k : ℕ) (b : B)
    (h : (p : B) ^ k * b = 0) : b = 0 := by
  induction k generalizing b with
  | zero => simpa using h
  | succ k ih => exact hB b (ih _ (by rw [← mul_assoc, ← pow_succ]; exact h))

theorem sat_le_ker {R B : Type} [CommRing R] [CommRing B] (p : ℕ) (K : Ideal R) (Φ : R →+* B)
    (hB : ∀ r : B, (p : B) * r = 0 → r = 0) (hK : K ≤ RingHom.ker Φ) : satI p K ≤ RingHom.ker Φ := by
  rintro r ⟨k, hk⟩
  have h := hK hk
  rw [RingHom.mem_ker, map_mul, map_pow, map_natCast] at h
  exact eq_zero_of_natCast_pow_mul_eq_zero p hB k _ h

theorem quotient_saturation_torsionFree {R : Type} [CommRing R] (p : ℕ) (K : Ideal R) (r : R ⧸ satI p K) (h : (p : R ⧸ satI p K) * r = 0) :
    r = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [← map_natCast (Ideal.Quotient.mk (satI p K)), ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h
  exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_saturation_of_natCast_mul_mem p K h)

end SaturatedIdeal
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation

noncomputable section
namespace ChangeOfWeight
namespace SaturatedIdeal

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A R : CompleteNoetherianLocalAlgebra E} {n : ℕ} {f : Unit → (A.R →ₐ[OE E] R.R)}
  {x : Fin n → R.R}

theorem ext_R (hR : IsCop (fun _ : Unit => A) n R f x) {B : CompleteNoetherianLocalAlgebra E} (Φ₁ Φ₂ : R.R →ₐ[OE E] B.R)
    (h1 : Φ₁.comp (f ()) = Φ₂.comp (f ())) (h2 : ∀ i, Φ₁ (x i) = Φ₂ (x i)) : Φ₁ = Φ₂ := by
  obtain ⟨φ, _, hu⟩ := hR.up B (fun _ => Φ₁.comp (f ())) (fun i => Φ₁ (x i))
    (fun i => LocalLiftingRing.A.map_max Φ₁ (hR.mem i))
  rw [hu Φ₁ ⟨fun _ => rfl, fun _ => rfl⟩, hu Φ₂ ⟨fun _ => h1.symm, fun i => (h2 i).symm⟩]

theorem lift_R (hR : IsCop (fun _ : Unit => A) n R f x) (a : Fin n → A.R) (ϖ : OE E) (c : ℕ)
    {B : CompleteNoetherianLocalAlgebra E} (hB : ∀ r : B.R, (l : B.R) * r = 0 → r = 0) (φ : A.R →ₐ[OE E] B.R) (b : Fin n → B.R)
    (hb : ∀ i, b i ∈ maximalIdeal B.R) (hab : ∀ i, φ (a i) = algebraMap (OE E) B.R ϖ ^ c * b i) :
    ∃ Φ : R.R →ₐ[OE E] B.R, Φ.comp (f ()) = φ ∧ (∀ i, Φ (x i) = b i) ∧
      satI l (dilatationRelationIdeal ϖ c x fun i => f () (a i)) ≤ RingHom.ker (Φ : R.R →+* B.R) := by
  obtain ⟨Φ, ⟨h1, h2⟩, -⟩ := hR.up B (fun _ => φ) b hb
  refine ⟨Φ, h1 (), h2, sat_le_ker l _ (Φ : R.R →+* B.R) hB ?_⟩
  rw [dilatationRelationIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  show Φ (algebraMap (OE E) R.R ϖ ^ c * x i - f () (a i)) = 0
  rw [map_sub, map_mul, map_pow, AlgHom.commutes, h2, ← AlgHom.comp_apply, h1 (), hab, sub_self]

theorem integers_eq_zero_of_prime_mul_eq_zero (r : OE E) (h : (l : OE E) * r = 0) : r = 0 := by
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (by simpa using congrArg (fun o : OE E => (o : Ql l)) h) l_ne
  · exact h

theorem sat_le_max (hR : IsCop (fun _ : Unit => A) n R f x) (fd : FiniteDimensional ℚ_[l] E)
    (a : Fin n → A.R) (ϖ : OE E) (c : ℕ) (hϖ : ‖((ϖ : OE E) : Ql l)‖ < 1) (z : OPt A)
    (hz : ∀ i, z (a i) ∈ spanAlgebraMapPow ϖ (c + 1) (OE E)) :
    satI l (dilatationRelationIdeal ϖ c x fun i => f () (a i)) ≤ maximalIdeal R.R := by
  choose w hw using fun i => Ideal.mem_span_singleton'.1 (hz i)
  let B := integersCompleteLocal E fd
  have hϖm : ϖ ∈ maximalIdeal B.R := B.lam ϖ hϖ
  obtain ⟨Φ, -, -, hk⟩ := lift_R (B := B) hR a ϖ c integers_eq_zero_of_prime_mul_eq_zero z (fun i => ϖ * w i)
    (fun i => Ideal.mul_mem_right _ _ hϖm) fun i => by
      change z (a i) = ϖ ^ c * (ϖ * w i)
      rw [← hw i]; simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring
  refine hk.trans fun r hr => ?_
  by_contra h
  have hu : IsUnit (Φ r) := (notMem_maximalIdeal.1 h).map Φ
  exact hu.ne_zero hr
end SaturatedIdeal
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation

noncomputable section
namespace ChangeOfWeight
namespace SaturatedIdeal

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A R : CompleteNoetherianLocalAlgebra E} {n : ℕ} {f : Unit → (A.R →ₐ[OE E] R.R)}
  {x : Fin n → R.R}

theorem eq_zero_of_uniformizer_pow_mul_eq_zero {B : Type} [CommRing B] [Algebra (OE E) B] {ϖ : OE E} (hϖ : Unif ϖ)
    (hB : ∀ r : B, (l : B) * r = 0 → r = 0) (c : ℕ) (r : B) (h : algebraMap (OE E) B ϖ ^ c * r = 0) :
    r = 0 := by
  obtain ⟨d, hd⟩ := hϖ.2 (l : OE E) norm_natCast_coefficientRing_lt_one
  refine eq_zero_of_natCast_pow_mul_eq_zero l hB c r ?_
  have : (l : B) = algebraMap (OE E) B ϖ * algebraMap (OE E) B d := by
    rw [← map_mul, ← hd, map_natCast]
  rw [this, mul_pow, mul_comm (algebraMap (OE E) B ϖ ^ c), mul_assoc, h, mul_zero]

theorem rel_q (a : Fin n → A.R) (ϖ : OE E) (c : ℕ) (i : Fin n) :
    Ideal.Quotient.mkₐ (OE E) (satI l (dilatationRelationIdeal ϖ c x fun i => f () (a i))) (f () (a i)) =
      algebraMap (OE E) _ ϖ ^ c * Ideal.Quotient.mkₐ (OE E) (satI l (dilatationRelationIdeal ϖ c x fun i => f () (a i))) (x i) := by
  rw [← map_pow, ← AlgHom.commutes (Ideal.Quotient.mkₐ (OE E) _), ← map_mul, eq_comm, ← sub_eq_zero,
    ← map_sub]
  refine Ideal.Quotient.eq_zero_iff_mem.2 (le_sat l _ (Ideal.subset_span ⟨i, ?_⟩))
  simp only [map_pow]

theorem up_q (hR : IsCop (fun _ : Unit => A) n R f x) (a : Fin n → A.R) {ϖ : OE E} (hϖ : Unif ϖ) (c : ℕ)
    {B : CompleteNoetherianLocalAlgebra E}
    (hB : ∀ r : B.R, (l : B.R) * r = 0 → r = 0) (φ : A.R →ₐ[OE E] B.R)
    (hφ : ∀ i, φ (a i) ∈ spanAlgebraMapPow ϖ c B.R * maximalIdeal B.R) :
    ∃! φ' : R.R ⧸ satI l (dilatationRelationIdeal ϖ c x fun i => f () (a i)) →ₐ[OE E] B.R,
      φ'.comp ((Ideal.Quotient.mkₐ (OE E) (satI l (dilatationRelationIdeal ϖ c x fun i => f () (a i)))).comp (f ())) = φ := by
  choose b hb hab using fun i => Ideal.mem_span_singleton_mul.1 (hφ i)
  obtain ⟨Φ, h1, h2, hk⟩ := lift_R hR a ϖ c hB φ b hb fun i => (hab i).symm
  let L := Ideal.Quotient.liftₐ (satI l (dilatationRelationIdeal ϖ c x fun i => f () (a i))) Φ fun r hr => RingHom.mem_ker.1 (hk hr)
  have hL : L.comp (Ideal.Quotient.mkₐ (OE E) (satI l (dilatationRelationIdeal ϖ c x fun i => f () (a i)))) = Φ :=
    AlgHom.ext fun r => rfl
  refine ⟨L, ?_, fun ψ hψ => ?_⟩
  · show L.comp ((Ideal.Quotient.mkₐ (OE E) _).comp (f ())) = φ
    rw [← AlgHom.comp_assoc, hL, h1]
  · replace hψ : ψ.comp ((Ideal.Quotient.mkₐ (OE E) _).comp (f ())) = φ := hψ
    apply Ideal.Quotient.algHom_ext
    rw [hL]
    refine ext_R hR _ _ (by rw [AlgHom.comp_assoc, hψ, h1]) fun i => ?_
    rw [h2]
    refine sub_eq_zero.1 (eq_zero_of_uniformizer_pow_mul_eq_zero hϖ hB c _ ?_)
    rw [mul_sub, hab, AlgHom.comp_apply, ← AlgHom.commutes ψ, ← map_pow, ← map_mul, ← rel_q,
      ← AlgHom.comp_apply, ← AlgHom.comp_apply, AlgHom.comp_assoc, hψ, sub_self]

end SaturatedIdeal
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem exists_dilatation_universal (fd : FiniteDimensional ℚ_[l] E) (ϖ : OE E) (hϖ : Unif ϖ) (B : CompleteNoetherianLocalAlgebra E) (z₀ : OPt B) (n c : ℕ)
    (a : Fin n → B.R) (ha : ∀ i, z₀ (a i) = 0) :
    ∃ (B₂ : CompleteNoetherianLocalAlgebra E) (ι₂ : B.R →ₐ[OE E] B₂.R) (X : Fin n → B₂.R),
      (∀ i, ι₂ (a i) = algebraMap (OE E) B₂.R ϖ ^ c * X i) ∧ (∀ i, X i ∈ maximalIdeal B₂.R) ∧
      (∀ r : B₂.R, (l : B₂.R) * r = 0 → r = 0) ∧
      (∀ (C : CompleteNoetherianLocalAlgebra E) (φ : B.R →ₐ[OE E] C.R), (∀ r : C.R, (l : C.R) * r = 0 → r = 0) →
        (∀ i, φ (a i) ∈ spanAlgebraMapPow ϖ c C.R * maximalIdeal C.R) → ∃ φ' : B₂.R →ₐ[OE E] C.R, φ'.comp ι₂ = φ) ∧
      ∀ q : Ideal B₂.R, q.IsPrime → (maximalIdeal B.R).map ι₂ ≤ q → (∀ i, X i ∈ q) →
        maximalIdeal B₂.R ≤ q := by
  obtain ⟨⟨R, f, x, hR⟩, hpts⟩ := PolarisedDeformation.C.cop l E Unit (fun _ => B) n fd
  have hmax := (hpts R f x hR).1
  have hS := ChangeOfWeight.SaturatedIdeal.sat_le_max hR fd a ϖ c hϖ.1 z₀ fun j => by rw [ha]; exact zero_mem _
  let S := ChangeOfWeight.SaturatedIdeal.satI l (ChangeOfWeight.SaturatedIdeal.dilatationRelationIdeal ϖ c x fun j => f () (a j))
  let mk : R.R →ₐ[OE E] R.R ⧸ S := Ideal.Quotient.mkₐ (OE E) S
  refine ⟨LocalLiftingRing.A.quotientCompleteLocal R _ hS, mk.comp (f ()), fun i => mk (x i), fun i => ChangeOfWeight.SaturatedIdeal.rel_q a ϖ c i,
    fun i => ?_, ChangeOfWeight.SaturatedIdeal.quotient_saturation_torsionFree l _, fun C φ hC hφ => ?_, fun q hq hB hX => ?_⟩
  · rw [LocalLiftingRing.A.quot_max R _ hS]
    exact Ideal.mem_map_of_mem _ (hR.mem i)
  · obtain ⟨φ', h, -⟩ := ChangeOfWeight.SaturatedIdeal.up_q hR a hϖ c hC φ hφ
    exact ⟨φ', h⟩
  · have h' : maximalIdeal R.R ≤ q.comap (mk : R.R →+* R.R ⧸ S) := ?_
    · rw [LocalLiftingRing.A.quot_max R _ hS]
      exact Ideal.map_le_iff_le_comap.2 h'
    rw [hmax]
    have hf : (maximalIdeal B.R).map (f ()) ≤ q.comap (mk : R.R →+* R.R ⧸ S) := by
      refine Ideal.map_le_iff_le_comap.2 fun b hb => ?_
      exact hB (Ideal.mem_map_of_mem (mk.comp (f ())) hb)
    refine sup_le (sup_le (iSup_le fun _ => hf) (Ideal.span_le.2 ?_)) ?_
    · rintro _ ⟨i, rfl⟩
      exact hX i
    · rw [← lam_map (A := B) (f ())]
      exact (Ideal.map_mono lam_le).trans hf

end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem kd_ker_point_eq_one (fd : FiniteDimensional ℚ_[l] E) (B : CompleteNoetherianLocalAlgebra E) (z₀ : OPt B) : quotientKrullDim B (RingHom.ker z₀) = 1 := by
  have hs : Function.Surjective (z₀ : B.R →+* OE E) := fun o => ⟨algebraMap (OE E) B.R o, by simp⟩
  show ringKrullDim (B.R ⧸ RingHom.ker (z₀ : B.R →+* OE E)) = 1
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hs), dim_O fd]

theorem lt_pt (fd : FiniteDimensional ℚ_[l] E) (B : CompleteNoetherianLocalAlgebra E) (z₀ : OPt B) {P : Ideal B.R} (hP : P.IsPrime)
    (hle : P ≤ RingHom.ker z₀) (hne : P ≠ RingHom.ker z₀) : (2 : WithBot ℕ∞) ≤ quotientKrullDim B P := by
  have h := kd_add_one_le_of_prime_lt (A := B) hP (lt_of_le_of_ne hle hne)
  rw [kd_ker_point_eq_one fd] at h
  exact le_trans (by norm_num) h

theorem le_of_succ {B : CompleteNoetherianLocalAlgebra E} {P : Ideal B.R} (hP : P ≠ ⊤) {j : ℕ} (h : quotientKrullDim B P + 1 ≤ (j + 1 + 1 : ℕ)) :
    quotientKrullDim B P ≤ (j + 1 : ℕ) := by
  obtain ⟨n, hn⟩ := exists_nat_eq_kd_of_ne_top (A := B) hP
  rw [hn] at h ⊢
  have : n + 1 ≤ j + 1 + 1 := by exact_mod_cast h
  exact_mod_cast (by omega : n ≤ j + 1)

theorem step (fd : FiniteDimensional ℚ_[l] E) (B : CompleteNoetherianLocalAlgebra E) (z₀ : OPt B) (S : Set B.R) (j : ℕ)
    (hS : ∀ P : Ideal B.R, P.IsPrime → P ≤ RingHom.ker z₀ → S ⊆ P → quotientKrullDim B P ≤ (j + 1 + 1 : ℕ)) :
    ∃ y ∈ RingHom.ker z₀, ∀ P : Ideal B.R, P.IsPrime → P ≤ RingHom.ker z₀ → S ⊆ P → y ∈ P →
      quotientKrullDim B P ≤ (j + 1 : ℕ) := by
  classical
  set 𝔭 := RingHom.ker z₀
  let Mn : Set (Ideal B.R) := {P | P ∈ (Ideal.span S).minimalPrimes ∧ P ≤ 𝔭 ∧ P ≠ 𝔭}
  have hfin : Mn.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing B.R (Ideal.span S)).subset
    fun P hP => hP.1
  have hnot : ¬ ((𝔭 : Set B.R) ⊆ ⋃ P ∈ Mn, P) := by
    have key := Ideal.subset_union_prime_finite hfin (f := id) ⊤ ⊤ (fun P hP _ _ => hP.1.1.1) (I := 𝔭)
    simp only [id] at key
    rw [key]
    rintro ⟨P, hP, hle⟩
    exact hP.2.2 (le_antisymm hP.2.1 hle)
  obtain ⟨y, hy𝔭, hyM⟩ := Set.not_subset.1 hnot
  refine ⟨y, hy𝔭, fun P hP hP𝔭 hSP hyP => ?_⟩
  obtain ⟨P₀, hP₀, hP₀P⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span S) (J := P)
    (Ideal.span_le.2 hSP)
  have hP₀p : P₀.IsPrime := hP₀.1.1
  by_cases h𝔭 : P₀ = 𝔭
  · have : P = 𝔭 := le_antisymm hP𝔭 (h𝔭 ▸ hP₀P)
    rw [this, kd_ker_point_eq_one fd]; exact_mod_cast (by omega : 1 ≤ j + 1)
  · have hyP₀ : y ∉ P₀ := fun h => hyM (Set.mem_biUnion ⟨hP₀, hP₀P.trans hP𝔭, h𝔭⟩ h)
    have hlt : P₀ < P := lt_of_le_of_ne hP₀P fun e => hyP₀ (e ▸ hyP)
    have h1 := kd_add_one_le_of_prime_lt (A := B) hP₀p hlt
    have h2 := hS P₀ hP₀p (hP₀P.trans hP𝔭) (fun s hs => hP₀.1.2 (Ideal.subset_span hs))
    exact le_of_succ hP.ne_top (h1.trans h2)

theorem exists_system_of_parameters_extension (fd : FiniteDimensional ℚ_[l] E) (B : CompleteNoetherianLocalAlgebra E) (z₀ : OPt B) (d : ℕ) :
    ∀ S : Set B.R, (∀ P : Ideal B.R, P.IsPrime → P ≤ RingHom.ker z₀ → S ⊆ P → quotientKrullDim B P ≤ (d + 1 : ℕ)) →
    ∃ y : Fin d → B.R, (∀ j, z₀ (y j) = 0) ∧ ∀ P : Ideal B.R, P.IsPrime → P ≤ RingHom.ker z₀ → S ⊆ P →
      (∀ j, y j ∈ P) → P = RingHom.ker z₀ := by
  induction d with
  | zero =>
    intro S hS
    refine ⟨Fin.elim0, fun j => j.elim0, fun P hP hle hSP _ => ?_⟩
    by_contra hne
    have h1 := lt_pt fd B z₀ hP hle hne
    have h2 := hS P hP hle hSP
    have := h1.trans h2
    norm_num at this
  | succ j ih =>
    intro S hS
    obtain ⟨y₀, hy₀, hy₀P⟩ := step fd B z₀ S j hS
    obtain ⟨y, hy, hPy⟩ := ih (insert y₀ S) fun P hP hle hSP =>
      hy₀P P hP hle (fun s hs => hSP (Set.mem_insert_of_mem _ hs)) (hSP (Set.mem_insert _ _))
    refine ⟨Fin.cons y₀ y, Fin.cases hy₀ hy, fun P hP hle hSP hyP => hPy P hP hle ?_ fun i => ?_⟩
    · exact Set.insert_subset (by simpa using hyP 0) hSP
    · simpa using hyP i.succ

end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem sPow (B : CompleteNoetherianLocalAlgebra E) (z₀ : OPt B) (K : Ideal B.R) (hK : K ≤ RingHom.ker z₀)
    (hiso : ∀ P : Ideal B.R, P.IsPrime → P ≤ RingHom.ker z₀ → K ≤ P → P = RingHom.ker z₀) :
    ∃ (s : B.R) (n : ℕ), z₀ s ≠ 0 ∧ ∀ b ∈ RingHom.ker z₀, s * b ^ n ∈ K := by
  classical
  set 𝔭 := RingHom.ker z₀
  have h𝔭 : 𝔭.IsPrime := RingHom.ker_isPrime _
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing B.R K
  let F : Finset (Ideal B.R) := (hfin.toFinset).filter (· ≠ 𝔭)
  have hnle : ∀ Q ∈ F, ¬ Q ≤ 𝔭 := fun Q hQ hle => by
    simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset] at hQ
    exact hQ.2 (hiso Q hQ.1.1.1 hle hQ.1.1.2)
  have hinf : ¬ F.inf id ≤ 𝔭 := by
    rw [h𝔭.inf_le']
    rintro ⟨Q, hQ, hle⟩
    exact hnle Q hQ hle
  obtain ⟨t, htJ, ht𝔭⟩ := SetLike.not_le_iff_exists.1 hinf
  have hrad : Ideal.span {t} * 𝔭 ≤ K.radical := by
    rw [← Ideal.sInf_minimalPrimes]
    refine le_sInf fun Q hQ => ?_
    by_cases hQ𝔭 : Q = 𝔭
    · exact Ideal.mul_le_right.trans hQ𝔭.ge
    · have hQF : Q ∈ F := by simp [F, hQ, hQ𝔭]
      have htQ : t ∈ Q := Finset.inf_le (f := id) hQF htJ
      exact Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem _).2 htQ)
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (Submodule.FG.mul
    (Submodule.fg_span_singleton t) (IsNoetherian.noetherian 𝔭))
  refine ⟨t ^ n, n, ?_, fun b hb => ?_⟩
  · rw [map_pow]; exact pow_ne_zero _ ht𝔭
  · rw [← mul_pow]
    exact hn (Ideal.pow_mem_pow (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hb) n)

theorem valUnif (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Unif ϖ) {o : OE E} (ho : o ≠ 0) :
    ∃ (a : ℕ) (u : OE E), IsUnit u ∧ o = ϖ ^ a * u := by
  classical
  have := noethO fd
  have hmax : maximalIdeal (OE E) = Ideal.span {ϖ} := le_antisymm
    (fun x hx => Ideal.mem_span_singleton.2 (hϖ.2 x (mem_lam.1 hx)))
    ((Ideal.span_singleton_le_iff_mem _).2 (mem_lam.2 hϖ.1))
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (OE E)) (maximalIdeal.isMaximal _).ne_top
  have hex : ∃ n, ¬ ϖ ^ n ∣ o := by
    by_contra h
    push Not at h
    apply ho
    rw [← Ideal.mem_bot, ← hbot, Ideal.mem_iInf]
    intro i
    rw [hmax, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.2 (h i)
  let n := Nat.find hex
  have hn : ¬ ϖ ^ n ∣ o := Nat.find_spec hex
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, pow_zero]; exact one_dvd _)
  have hdv : ϖ ^ (n - 1) ∣ o := by
    by_contra h
    exact Nat.find_min hex (by omega : n - 1 < n) h
  obtain ⟨u, hu⟩ := hdv
  refine ⟨n - 1, u, unit_iff.2 fun h => hn ?_, hu⟩
  obtain ⟨c, hc⟩ := hϖ.2 u h
  exact ⟨c, by rw [hu, hc, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]⟩

end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 FramedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem power_mem_aux {C : Type} [CommRing C] [Algebra (OE E) C] {ϖ : OE E} {M : ℕ} {r : C}
    (h : r ∈ spanAlgebraMapPow ϖ M C) : ∃ t : C, r = algebraMap (OE E) C ϖ ^ M * t := by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 h
  exact ⟨t, rfl⟩

theorem pow_mul_mem_spanAlgebraMapPow {C : Type} [CommRing C] [Algebra (OE E) C] (ϖ : OE E) (M : ℕ) (t : C) :
    algebraMap (OE E) C ϖ ^ M * t ∈ spanAlgebraMapPow ϖ M C :=
  Ideal.mem_span_singleton.2 ⟨t, rfl⟩

theorem lam_norm (fd : FiniteDimensional ℚ_[l] E) (B : CompleteNoetherianLocalAlgebra E) (z₀ : OPt B) {b : B.R} (hb : b ∈ maximalIdeal B.R) :
    ‖((z₀ b : OE E) : Ql l)‖ < 1 :=
  mem_lam.1 (LocalLiftingRing.A.map_max (R := B) (A := integersCompleteLocal E fd) z₀ hb)

theorem fin2 (fd : FiniteDimensional ℚ_[l] E) (ϖ : OE E) (B B₂ : CompleteNoetherianLocalAlgebra E) (z₀ : OPt B) (ι₂ : B.R →ₐ[OE E] B₂.R)
    (N m M₂ : ℕ) (X : Fin N → B₂.R) (T : Fin m → B₂.R) (hM₂ : 1 ≤ M₂) (hϖ1 : ‖((ϖ : OE E) : Ql l)‖ < 1)
    (hXm : ∀ i, X i ∈ maximalIdeal B₂.R) (hT : ∀ j, ∃ e : ℕ, T j ^ e ∈ Ideal.span (Set.range X))
    (hball : ∀ b, z₀ b = 0 → ι₂ b ∈ spanAlgebraMapPow ϖ M₂ B₂.R)
    (hgen : ∀ q : Ideal B₂.R, q.IsPrime → (maximalIdeal B.R).map ι₂ ≤ q → (∀ i, X i ∈ q) → (∀ j, T j ∈ q) →
      maximalIdeal B₂.R ≤ q) :
    ∃ ψ : PS E N →ₐ[OE E] B₂.R, (∀ i, ψ (MvPowerSeries.X i) = X i) ∧ (ψ : PS E N →+* B₂.R).Finite := by
  obtain ⟨ψ, hψ⟩ := ps_ex B₂ X hXm
  refine ⟨ψ, hψ, fin_hom (A := mvPowerSeriesCompleteLocal fd (Fin N)) ψ fun q hq h => ?_⟩
  have hX : ∀ i, X i ∈ q := fun i => by
    have := h (Ideal.mem_map_of_mem _ (mem_max.2 (by simp) : (MvPowerSeries.X i : PS E N) ∈
      maximalIdeal (mvPowerSeriesCompleteLocal fd (Fin N)).R))
    convert this using 1; exact (hψ i).symm
  have hlam : lam B₂ ≤ q := by
    rw [← lam_map (A := mvPowerSeriesCompleteLocal fd (Fin N)) ψ]
    exact (Ideal.map_mono lam_le).trans h
  have hϖq : algebraMap (OE E) B₂.R ϖ ∈ q := hlam (mem_lam' hϖ1)
  refine hgen q hq ?_ hX fun j => ?_
  · refine Ideal.map_le_iff_le_comap.2 fun b hb => ?_
    rw [Ideal.mem_comap]
    have hz : z₀ (b - algebraMap (OE E) B.R (z₀ b)) = 0 := by simp
    obtain ⟨t, ht⟩ := power_mem_aux (hball _ hz)
    have : ι₂ b = algebraMap (OE E) B₂.R (z₀ b) + algebraMap (OE E) B₂.R ϖ ^ M₂ * t := by
      rw [← ht, map_sub, AlgHom.commutes]; ring
    rw [this]
    refine q.add_mem (hlam (mem_lam' (lam_norm fd B z₀ hb))) (q.mul_mem_right _ ?_)
    exact q.pow_mem_of_mem hϖq _ (by omega)
  · obtain ⟨e, he⟩ := hT j
    exact hq.mem_of_pow_mem e ((Ideal.span_le.2 (Set.range_subset_iff.2 hX)) he)

end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem unitS (ϖ : OE E) (hϖ1 : ‖((ϖ : OE E) : Ql l)‖ < 1) (B B₂ : CompleteNoetherianLocalAlgebra E) (z₀ : OPt B)
    (ι₂ : B.R →ₐ[OE E] B₂.R) (M₂ a : ℕ) (ha : a < M₂)
    (hball : ∀ b, z₀ b = 0 → ι₂ b ∈ spanAlgebraMapPow ϖ M₂ B₂.R) (s : B.R) (u : OE E) (hu : IsUnit u)
    (hs : z₀ s = ϖ ^ a * u) : ∃ v : B₂.R, IsUnit v ∧ ι₂ s = algebraMap (OE E) B₂.R ϖ ^ a * v := by
  have hz : z₀ (s - algebraMap (OE E) B.R (z₀ s)) = 0 := by simp
  obtain ⟨t, ht⟩ := power_mem_aux (hball _ hz)
  have hm : algebraMap (OE E) B₂.R ϖ ^ (M₂ - a) * t ∈ maximalIdeal B₂.R :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (B₂.lam ϖ hϖ1) _ (by omega))
  refine ⟨algebraMap (OE E) B₂.R u + algebraMap (OE E) B₂.R ϖ ^ (M₂ - a) * t, ?_, ?_⟩
  · by_contra hv
    have h1 : algebraMap (OE E) B₂.R u + algebraMap (OE E) B₂.R ϖ ^ (M₂ - a) * t ∈ maximalIdeal B₂.R :=
      (mem_maximalIdeal _).2 hv
    have h2 := sub_mem h1 hm
    rw [add_sub_cancel_right] at h2
    exact (mem_maximalIdeal _).1 h2 (hu.map _)
  · have e1 : ι₂ s = algebraMap (OE E) B₂.R (z₀ s) + algebraMap (OE E) B₂.R ϖ ^ M₂ * t := by
      rw [← ht, map_sub, AlgHom.commutes]; ring
    rw [e1, hs, map_mul, map_pow, mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' ha.le]

theorem tPow (ϖ : OE E) (hϖ : Unif ϖ) (B B₂ : CompleteNoetherianLocalAlgebra E) (ι₂ : B.R →ₐ[OE E] B₂.R)
    (hB₂ : ∀ r : B₂.R, (l : B₂.R) * r = 0 → r = 0) (N : ℕ) (A : Fin N → B.R) (X : Fin N → B₂.R)
    (M' M₂ a n : ℕ) (hM' : a + n * M₂ ≤ M') (hA : ∀ i, ι₂ (A i) = algebraMap (OE E) B₂.R ϖ ^ M' * X i)
    (s g : B.R) (T v : B₂.R) (hv : IsUnit v) (hsv : ι₂ s = algebraMap (OE E) B₂.R ϖ ^ a * v)
    (hg : ι₂ g = algebraMap (OE E) B₂.R ϖ ^ M₂ * T) (hK : s * g ^ n ∈ Ideal.span (Set.range A)) :
    T ^ n ∈ Ideal.span (Set.range X) := by
  set ϖ' := algebraMap (OE E) B₂.R ϖ
  have h1 : ι₂ (s * g ^ n) ∈ Ideal.span {ϖ' ^ M'} * Ideal.span (Set.range X) := by
    have hmap := Ideal.mem_map_of_mem (ι₂ : B.R →+* B₂.R) hK
    rw [Ideal.map_span] at hmap
    refine (Ideal.span_le.2 ?_) hmap
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    show ι₂ (A i) ∈ _
    rw [hA i]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨w, hw, hw'⟩ := Ideal.mem_span_singleton_mul.1 h1
  rw [map_mul, map_pow, hsv, hg, mul_pow, ← pow_mul] at hw'
  have h2 : ϖ' ^ (a + n * M₂) * (v * T ^ n - ϖ' ^ (M' - (a + n * M₂)) * w) = 0 := by
    have e : ϖ' ^ M' = ϖ' ^ (a + n * M₂) * ϖ' ^ (M' - (a + n * M₂)) := by
      rw [← pow_add, Nat.add_sub_cancel' hM']
    rw [e] at hw'
    generalize M' - (a + n * M₂) = c at hw' ⊢
    rw [mul_comm M₂ n] at hw'
    linear_combination -hw'
  have h3 := ChangeOfWeight.SaturatedIdeal.eq_zero_of_uniformizer_pow_mul_eq_zero hϖ hB₂ _ _ h2
  have h4 : v * T ^ n ∈ Ideal.span (Set.range X) := by
    rw [sub_eq_zero.1 h3]; exact Ideal.mul_mem_left _ _ hw
  obtain ⟨v', hv'⟩ := hv.exists_left_inv
  have := Ideal.mul_mem_left _ v' h4
  rwa [← mul_assoc, hv', one_mul] at this

end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthAnnihilationGluing

theorem killLen {T : Type} [CommRing T] (P : Ideal T) [P.IsPrime] (M : Type) [AddCommGroup M]
    [Module T M] (f : T) (hf : f ∉ P) (hk : ∀ v : M, f • v = 0) : lgP P M = 0 := by
  unfold lgP
  rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
  intro x
  exact ⟨f, hf, hk x⟩

theorem numCore (k n l₀ dS : ℕ) (h1 : k + n = dS) (h2 : k ≤ dS - l₀) (h3 : n ≤ l₀) (h4 : l₀ ≤ dS) :
    n = l₀ ∧ k = dS - l₀ := by
  omega

theorem castCore (d : WithBot ℕ∞) (n l₀ dS : ℕ) (h1 : d + ((n : ℕ∞) : WithBot ℕ∞) = (dS : WithBot ℕ∞))
    (h2 : d ≤ ((dS - l₀ : ℕ) : WithBot ℕ∞)) (h3 : n ≤ l₀) (h4 : l₀ ≤ dS) :
    n = l₀ ∧ d = ((dS - l₀ : ℕ) : WithBot ℕ∞) := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h1
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((dS - l₀ : ℕ) : WithBot ℕ∞) := h2
      norm_cast at this
    | coe k =>
      have e1 : k + n = dS := by exact_mod_cast h1
      have e2 : k ≤ dS - l₀ := by
        have h2' := h2
        rw [← WithBot.coe_natCast, WithBot.coe_le_coe, Nat.cast_le] at h2'
        exact h2'
      obtain ⟨r1, r2⟩ := numCore k n l₀ dS e1 e2 h3 h4
      refine ⟨r1, ?_⟩
      rw [r2]
      rfl

end LengthAnnihilationGluing
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthAnnihilationGluing

theorem oneGlue_holds : T.OneGlue := by
  intro T _ Ob 𝒦 I S _ ι V m ξ _ a l₀ dS hI hle hF hS hht hdeg hdim hub hl
  have hIξ : I ≤ ξ := by
    intro f hfI
    by_contra hf
    obtain ⟨j, hj⟩ := hS
    exact hj (killLen ξ _ f hf ((hI.2 j).2 f hfI))
  have hfm := hdim ξ inferInstance hIξ
  have hfin : (ξ.comap ι).height ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top l₀) hht
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hn] at hfm hht hdeg
  have hn' : n ≤ l₀ := by exact_mod_cast hht
  obtain ⟨hnl, hd⟩ := castCore _ n l₀ dS hfm hub hn' hl
  subst hnl
  have hdeg' : ∀ j, lgP ξ (𝒦.K j V) ≠ 0 → j = a + n := by
    intro j hj
    obtain ⟨h1, h2⟩ := hdeg j hj
    have h1' : a + n ≤ j := by exact_mod_cast h1
    omega
  refine ⟨ξ, inferInstance, hle, le_of_eq hd.symm, hF, a + n, ?_, fun j hj => hdeg' j hj⟩
  obtain ⟨j, hj⟩ := hS
  rw [← hdeg' j hj]
  exact hj

end LengthAnnihilationGluing

theorem oneGlueHolds : T.OneGlue := LengthAnnihilationGluing.oneGlue_holds

end ChangeOfWeight
end
end
