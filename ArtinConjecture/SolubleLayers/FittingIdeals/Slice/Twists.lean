import ArtinConjecture.SolubleLayers.FittingIdeals.Slice.CoefficientField
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.FreeLevels
import ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
namespace ArtinSoluble.R.Nine
open Polynomial Iwasawa Aux

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S T Q : Set (Place p)}

variable (D) in
include D in
theorem odd : p ≠ 2 := by have := D.seven_le; omega

variable (D) in
theorem complex : TotallyComplex D.K.toSubgroup := D.E.complex.mono D.K_le_E

theorem eventually_ne {G : Type} [CommGroup G] [IsMulTorsionFree G] {g z : G} (h : g ≠ 1 ∨ z ≠ 1) :
    ∀ᶠ n : ℕ in Filter.cofinite, g * z ^ n ≠ 1 := by
  by_cases hz : z = 1
  · exact .of_forall (by simp_all)
  · exact ((mul_right_injective g).comp (injective_pow_iff_not_isOfFinOrder.mpr
      (not_isOfFinOrder_of_isMulTorsionFree hz))).tendsto_cofinite.eventually (Filter.eventually_cofinite_ne 1)

variable (D) in
theorem exists_good : ∃ z : D.GK, eps p z = 1 ∧ D.toΓ z ≠ 1 := by
  obtain ⟨t, ht⟩ := exists_ne (1 : D.Γ)
  obtain ⟨z, -, hz, rfl⟩ := D.exists_toΓ_eq t
  exact ⟨z, hz, ht⟩

theorem rich_toGamma_ne_one_and_ne_one {G : Type} [CommGroup G] [IsMulTorsionFree G] (a : D.GK →* G) {z : D.GK} (hz : eps p z = 1)
    (ha : a z ≠ 1) : Rich D.K.toSubgroup {x | ∃ h : x ∈ D.K, D.toΓ ⟨x, h⟩ ≠ 1 ∧ a ⟨x, h⟩ ≠ 1} := by
  obtain ⟨y, hy, h1, h2⟩ : ∃ y : D.GK, eps p y = 1 ∧ D.toΓ y ≠ 1 ∧ a y ≠ 1 := by
    obtain ⟨y, hy, h⟩ := exists_good D
    obtain ⟨n, hn⟩ := ((eventually_ne (z := D.toΓ z) (.inl h)).and (eventually_ne (g := a y) (.inr ha))).exists
    exact ⟨y * z ^ n, by simp [hy, hz], by simpa using hn⟩
  refine .of_mul fun g hg => ?_
  have key : ∀ g : D.GK, ∀ᶠ n : ℕ in Filter.cofinite, D.toΓ (g * y ^ n) ≠ 1 ∧ a (g * y ^ n) ≠ 1 := fun g => by
    simp only [map_mul, map_pow]
    exact (eventually_ne (.inr h1)).and (eventually_ne (.inr h2))
  obtain ⟨n, hn, hn'⟩ := ((key 1).and (key ⟨g, hg.1⟩)).exists
  rw [one_mul] at hn
  exact ⟨(y ^ n : D.GK), ⟨(y ^ n).2, by simp [hy]⟩, ⟨(y ^ n).2, hn⟩, ⟨(⟨g, hg.1⟩ * y ^ n : D.GK).2, hn'⟩⟩

theorem toCl_eq_of_ramKer {g h : D.GK} (e : (g : 𝔾 p)⁻¹ * h ∈ ramKer D.K S) : toCl _ S g = toCl _ S h := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← cl_coe]; exact cl_eq_one_of_mem_ramKer e

theorem toΓ_eq_of_toCl (hS : pPlaces p ⊆ S) {g h : D.GK} (e : toCl _ S g = toCl _ S h) : D.toΓ g = D.toΓ h := by
  rw [← D.clToΓ_toCl hS, e, D.clToΓ_toCl]

theorem goodModulus_union (hS : D.IsGoodModulus S) (hQ : IsPrimeSet D.K Q) (h : ∀ w ∈ Q, D.Good w ∧ w.IsDeep D.K) :
    D.IsGoodModulus (S ∪ Q) :=
  ⟨⟨hS.toIsLevel.union hQ, hS.R_subset.trans Set.subset_union_left⟩,
    fun w hw hp => hw.elim (hS.good w · hp) (h w · |>.1), fun w hw hp => hw.elim (hS.deep w · hp) (h w · |>.2)⟩

theorem good_prime {w : Place p} (hg : D.Good w) (hd : w.IsDeep D.K) : ∀ v ∈ w.prime D.K, D.Good v ∧ v.IsDeep D.K := by
  rintro _ ⟨g, h, rfl⟩
  exact ⟨(D.good_smul (D.K_le_F h)).mpr hg, hd.smul h⟩

theorem exists_prime (hS : IsLevel D.K S) {g : D.GK} (hg : eps p g = 1) (hΓ : D.toΓ g ≠ 1) :
    ∃ (w : Place p) (τ φ : D.GK), Marked.IsDeep ⟨w, τ, φ⟩ D.K ∧ D.Good w ∧ w ∉ S ∧ (g : 𝔾 p)⁻¹ * φ ∈ ramKer D.K S := by
  obtain ⟨q, hq, -, -, hqS, hφ, he, -⟩ := chebotarev hS.toIsPrimeSet g.2 Set.countable_empty
  have hp := hq.moving.not_mem_pPlaces
  refine ⟨q.w, ⟨q.τ, hq.isTau.1.2⟩, ⟨q.φ, hq.isFrob.1⟩, ⟨hq, (hq.isFrob.isDeep_iff hp).mpr (he.trans hg)⟩,
    ⟨hp, q.φ, hq.isFrob.mem_D, hq.isFrob.1, ?_⟩, by simpa using hqS 1, hφ⟩
  rwa [← toΓ_eq_of_toCl hS.pPlaces_subset (toCl_eq_of_ramKer (g := g) (h := ⟨q.φ, hq.isFrob.1⟩) hφ)]

theorem exists_aux {G : Type} [CommGroup G] [IsMulTorsionFree G] (a : Cl D.K.toSubgroup S →* G) {z : D.GK}
    (hz : eps p z = 1) (ha : a (toCl _ S z) ≠ 1) (hT : IsLevel D.K T) (hST : S ⊆ T) :
    ∃ Q, IsPrimeSet D.K Q ∧ (∀ w ∈ Q, D.Good w ∧ w.IsDeep D.K) ∧ (∀ w ∈ Q, ∀ g : 𝔾 p, g • w ∉ T) ∧
      Onto D.K ℤ_[p] T Q ∧ ∀ w ∈ Q, ∀ φ : D.GK, w.IsFrob D.K φ → a (toCl _ S φ) ≠ 1 := by
  obtain ⟨Q, hQ, hd, ho⟩ := exists_onto (odd D) (complex D) hT (rich_toGamma_ne_one_and_ne_one (a.comp (toCl _ S).toMonoidHom) hz ha)
  have key : ∀ w ∈ Q, ∀ φ : D.GK, w.IsFrob D.K φ → D.toΓ φ ≠ 1 ∧ a (toCl _ S φ) ≠ 1 := by
    intro w hw φ hφ
    obtain ⟨x, ⟨hx, h⟩, hx', e⟩ := hQ.cl_frob hw hφ
    simp only [cl_coe, cl_of_mem hx'] at e
    rw [e S hST, toΓ_eq_of_toCl hT.pPlaces_subset (e T le_rfl)]; exact h
  refine ⟨Q, hQ.primeSet, fun w hw => ⟨?_, hd w hw⟩, hQ.avoid, ho, fun w hw φ hφ => (key w hw φ hφ).2⟩
  obtain ⟨φ, hφ⟩ := w.exists_isFrob D.K
  exact ⟨(hd w hw).1.not_mem_pPlaces, φ, hφ.mem_D, hφ.1, (key w hw ⟨φ, hφ.1⟩ hφ).1⟩

theorem exists_good_aux (hT : IsLevel D.K T) :
    ∃ Q, IsPrimeSet D.K Q ∧ (∀ w ∈ Q, D.Good w ∧ w.IsDeep D.K) ∧ (∀ w ∈ Q, ∀ g : 𝔾 p, g • w ∉ T) ∧ Onto D.K ℤ_[p] T Q := by
  obtain ⟨z, hz, h⟩ := exists_good D
  obtain ⟨Q, a, b, c, d, -⟩ := exists_aux (D.clToΓ hT.pPlaces_subset).toMonoidHom hz
    ((D.clToΓ_toCl hT.pPlaces_subset z).trans_ne h) hT le_rfl
  exact ⟨Q, a, b, c, d⟩

variable (D) (Λ κ : Type) [CommRing Λ] [Field κ] [Algebra Λ κ] (S₀ W : Set (Place p))

structure Point where
  S : Set (Place p)
  good : D.IsGoodModulus S
  le : S₀ ⊆ S
  f : Iwasawa Λ (Cl D.K.toSubgroup S) →ₐ[Λ] κ
  a : Cl D.K.toSubgroup S →* Multiplicative ℤ_[p]
  gen : ∀ x, a x ≠ 1 → ∀ P : Λ[X], P.coeff 0 = 1 → aeval (f (of Λ x)) P ≠ 0
  reg : ∀ v ∈ S, v ∉ W → ∃ x : D.GK, x • v = v ∧ a (toCl _ S x) ≠ 1
  z : D.GK
  z_mem : z ∈ inertiaOff D.K.toSubgroup S₀
  eps_z : eps p z = 1
  a_z : a (toCl _ S z) ≠ 1

variable {D Λ κ S₀ W}

noncomputable def Point.χ (P : Point D Λ κ S₀ W) : D.GK →* κ :=
  P.f.toMonoidHom.comp ((of Λ).comp (toCl _ P.S).toMonoidHom)

end ArtinSoluble.R.Nine
