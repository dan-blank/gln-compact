import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianFiniteKernelFromTorsion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianQuasiFiniteOfFiniteKernel
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianQuasiFiniteOfUnit
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_locallyQuasiFinite_schemeNsmul_of_charP


open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

open CategoryTheory.Limits

namespace E5Aux
open GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

theorem pow_eq_nsmul (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t f) :
    (letI := G.pointGroup t; x ^ n) = G.nsmul t n x := by
  let := G.pointGroup t
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, G.nsmul_succ]; rfl

theorem comp_nsmul_idPoint (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp x (G.nsmul f n idPoint) = G.nsmul t n x := by
  have h : GoodReductionJacobian.schemeHomOverComp x.1 x.2 (G.nsmul f n idPoint)
      = G.nsmul t n (GoodReductionJacobian.schemeHomOverComp x.1 x.2 idPoint) :=
    G.nsmul_natural f t x.1 x.2 n idPoint
  have hid : GoodReductionJacobian.schemeHomOverComp x.1 x.2 (idPoint (f := f)) = x :=
    Subtype.ext (Category.comp_id x.1)
  rw [hid] at h
  rw [← h]
  rfl

theorem nsmul_mul (G : RelativeGroupLaw R f) (hc : G.IsCommutative) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x y : SchemeHomOver t f) :
    G.nsmul t n (G.mul t x y) = G.mul t (G.nsmul t n x) (G.nsmul t n y) := by
  let : CommGroup (SchemeHomOver t f) := { G.pointGroup t with mul_comm := hc t }
  rw [← pow_eq_nsmul, ← pow_eq_nsmul, ← pow_eq_nsmul]
  exact mul_pow x y n

theorem baseChangePointToBase_nsmul {R' : Type u} [CommRing R']
    (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)) (G : RelativeGroupLaw R f)
    {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R')) (n : ℕ)
    (x : SchemeHomOver t' (baseChangeStr ι f)) :
    baseChangePointToBase ι ((G.baseChange ι).nsmul t' n x) = G.nsmul _ n (baseChangePointToBase ι x) := by
  induction n with
  | zero => exact baseChangePointToBase_one ι G t'
  | succ n ih => rw [nsmul_succ, nsmul_succ, baseChangePointToBase_mul, ih]

end E5Aux

open E5Aux GoodReductionJacobian.RelativeGroupLaw in
theorem solution
    {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    (G : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    LocallyQuasiFinite (G.schemeNsmul p) := by
  classical
  have : IsProper f := hA.proper
  have hc : G.IsCommutative := fun t x y => hcomm t x y

  let u : SchemeHomOver f f := G.nsmul f p idPoint
  have hu1 : u.1 = G.schemeNsmul p := rfl
  have hu : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (G.mul t x y) u =
        G.mul t (NeronModelInfra.schemeHomOverComp x u) (NeronModelInfra.schemeHomOverComp y u) := by
    intro T t x y
    simp only [u, comp_nsmul_idPoint]
    exact nsmul_mul G hc t p x y
  rw [← hu1]
  refine locallyQuasiFinite_of_finite_setOf_schemeHomOverComp_eq_one G G u hu ?_
  intro Ω _ _ t

  have : CharP Ω p := by
    obtain ⟨φ, -⟩ : ∃ φ : CommRingCat.of K ⟶ CommRingCat.of Ω, Spec.map φ = t :=
      ⟨Spec.preimage t, Spec.map_preimage t⟩
    exact charP_of_injective_ringHom φ.hom.injective p

  obtain ⟨ℓ, hℓ, hℓp⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p := by
    by_cases h2 : p = 2
    · exact ⟨3, Nat.prime_three, by omega⟩
    · exact ⟨2, Nat.prime_two, fun h => h2 h.symm⟩
  have hℓΩ : (ℓ : Ω) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff Ω p] at h0
    exact hℓp ((Nat.prime_dvd_prime_iff_eq (Fact.out) hℓ).mp h0).symm

  let GΩ := G.baseChange t
  let uΩ : SchemeHomOver (baseChangeStr t f) (baseChangeStr t f) := GΩ.nsmul _ p idPoint
  have hcΩ : GΩ.IsCommutative := hc.baseChange t
  have huΩ : ∀ {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of Ω)) (x y : SchemeHomOver s (baseChangeStr t f)),
      NeronModelInfra.schemeHomOverComp (GΩ.mul s x y) uΩ =
        GΩ.mul s (NeronModelInfra.schemeHomOverComp x uΩ) (NeronModelInfra.schemeHomOverComp y uΩ) := by
    intro T s x y
    simp only [uΩ, comp_nsmul_idPoint]
    exact nsmul_mul GΩ hcΩ s p x y
  have hfinΩ := finite_setOf_schemeHomOverComp_eq_one_of_isProper_of_forall_isTorsionPoint Ω GΩ GΩ
    (fun s x y => hcΩ s x y) uΩ huΩ ℓ hℓ.two_le hℓΩ (by
      intro x hxℓ hxu

      let := GΩ.pointGroup (𝟙 (Spec (CommRingCat.of Ω)))
      have h1 : x ^ ℓ = 1 := by
        rw [pow_eq_nsmul]; exact hxℓ
      have h2 : x ^ p = 1 := by
        rw [pow_eq_nsmul, ← comp_nsmul_idPoint]; exact hxu
      have h3 : x ^ (Nat.gcd ℓ p) = 1 := pow_gcd_eq_one.mpr ⟨h1, h2⟩
      have hg : Nat.gcd ℓ p = 1 := (Nat.coprime_primes hℓ Fact.out).mpr hℓp
      rw [hg, pow_one] at h3
      exact h3)

  let e : SchemeHomOver t f → SchemeHomOver (𝟙 (Spec (CommRingCat.of Ω))) (baseChangeStr t f) :=
    fun x => baseChangePointOfBase t (GoodReductionJacobian.schemeHomOverComp (𝟙 _) rfl x)
  have he : Function.Injective e := by
    intro x y hxy
    have := congrArg (baseChangePointToBase t) hxy
    simp only [e, baseChangePointToBase_ofBase] at this
    have := congrArg Subtype.val this
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, Category.id_comp] at this
    exact Subtype.ext this
  refine (hfinΩ.preimage he.injOn).subset ?_
  intro x hx
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢

  apply (baseChangePointEquiv t (𝟙 _)).injective
  change baseChangePointToBase t _ = baseChangePointToBase t _
  rw [comp_nsmul_idPoint, baseChangePointToBase_nsmul, baseChangePointToBase_one]
  simp only [e, baseChangePointToBase_ofBase]
  rw [← G.nsmul_natural t _ (𝟙 _) rfl p x, ← comp_nsmul_idPoint, hx]
  exact G.one_natural t _ (𝟙 _) rfl
end S_GoodReductionJacobian_RelativeGroupLaw_locallyQuasiFinite_schemeNsmul_of_charP
end FermatProofs
section

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u
theorem GoodReductionJacobian.RelativeGroupLaw.locallyQuasiFinite_schemeNsmul_of_charP
    {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    (G : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    LocallyQuasiFinite (G.schemeNsmul p) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_locallyQuasiFinite_schemeNsmul_of_charP.solution
end
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_locallyQuasiFinite_schemeNsmul_of_field

p2m_open "CategoryTheory AlgebraicGeometry NeronModelInfra~schemeHomOverComp GoodReductionJacobian"

universe u

theorem solution
    {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    (G : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (n : ℕ) (hn : 0 < n) :
    LocallyQuasiFinite (G.schemeNsmul n) := by
  classical

  have pow_eq_nsmul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (m : ℕ) (x : SchemeHomOver t f),
      (letI := G.pointGroup t; x ^ m) = G.nsmul t m x := by
    intro T t m x
    let := G.pointGroup t
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, ih, G.nsmul_succ]; rfl
  have schemeHomOverComp_idPoint : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)}
      (x : SchemeHomOver t f), schemeHomOverComp x.1 x.2 (RelativeGroupLaw.idPoint (f := f)) = x :=
    fun x => Subtype.ext (Category.comp_id x.1)
  have nsmul_coe : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)} (m : ℕ) (x : SchemeHomOver t f),
      (G.nsmul t m x).1 = x.1 ≫ G.schemeNsmul m := by
    intro T t m x
    have h : schemeHomOverComp x.1 x.2 (G.nsmul f m RelativeGroupLaw.idPoint)
        = G.nsmul t m (schemeHomOverComp x.1 x.2 RelativeGroupLaw.idPoint) :=
      G.nsmul_natural f t x.1 x.2 m RelativeGroupLaw.idPoint
    rw [schemeHomOverComp_idPoint] at h
    exact (congrArg Subtype.val h).symm
  have schemeNsmul_mul : ∀ m k : ℕ, G.schemeNsmul (m * k) = G.schemeNsmul k ≫ G.schemeNsmul m := by
    intro m k
    let := G.pointGroup f
    have h : G.nsmul f (m * k) RelativeGroupLaw.idPoint = G.nsmul f m (G.nsmul f k RelativeGroupLaw.idPoint) := by
      rw [← pow_eq_nsmul, ← pow_eq_nsmul, ← pow_eq_nsmul, ← pow_mul, Nat.mul_comm]
    calc G.schemeNsmul (m * k)
        = (G.nsmul f (m * k) RelativeGroupLaw.idPoint).1 := rfl
      _ = (G.nsmul f m (G.nsmul f k RelativeGroupLaw.idPoint)).1 := congrArg Subtype.val h
      _ = (G.nsmul f k RelativeGroupLaw.idPoint).1 ≫ G.schemeNsmul m := nsmul_coe m _
      _ = G.schemeNsmul k ≫ G.schemeNsmul m := rfl

  have : IsProper f := hA.proper
  rcases CharP.exists K with ⟨p, hp⟩
  rcases CharP.char_is_prime_or_zero K p with hprime | rfl
  · have := Fact.mk hprime

    have hpk : ∀ a : ℕ, LocallyQuasiFinite (G.schemeNsmul (p ^ a)) := by
      intro a
      induction a with
      | zero =>
        rw [pow_zero]
        exact GoodReductionJacobian.RelativeGroupLaw.locallyQuasiFinite_schemeNsmul_of_isUnit G hcomm 1
          (by rw [Nat.cast_one]; exact isUnit_one)
      | succ a ih =>
        rw [pow_succ, schemeNsmul_mul]
        have := ih
        have : LocallyQuasiFinite (G.schemeNsmul p) :=
          GoodReductionJacobian.RelativeGroupLaw.locallyQuasiFinite_schemeNsmul_of_charP G hA hcomm p
        infer_instance
    obtain ⟨a, m, hm, rfl⟩ : ∃ a m : ℕ, ¬ p ∣ m ∧ n = p ^ a * m :=
      ⟨n.factorization p, n / p ^ n.factorization p, Nat.not_dvd_ordCompl hprime hn.ne',
        (Nat.ordProj_mul_ordCompl_eq_self n p).symm⟩
    have hmunit : IsUnit (m : K) := by
      rw [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff K p]
      exact hm
    rw [mul_comm, schemeNsmul_mul]
    have := hpk a
    have : LocallyQuasiFinite (G.schemeNsmul m) :=
      GoodReductionJacobian.RelativeGroupLaw.locallyQuasiFinite_schemeNsmul_of_isUnit G hcomm m hmunit
    infer_instance
  ·
    have : CharZero K := CharP.charP_to_charZero K
    exact GoodReductionJacobian.RelativeGroupLaw.locallyQuasiFinite_schemeNsmul_of_isUnit G hcomm n
      (isUnit_iff_ne_zero.mpr (by exact_mod_cast hn.ne'))
end S_GoodReductionJacobian_RelativeGroupLaw_locallyQuasiFinite_schemeNsmul_of_field
end FermatProofs
section

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u
theorem GoodReductionJacobian.RelativeGroupLaw.locallyQuasiFinite_schemeNsmul_of_field
    {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    (G : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (n : ℕ) (hn : 0 < n) :
    LocallyQuasiFinite (G.schemeNsmul n) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_locallyQuasiFinite_schemeNsmul_of_field.solution
end
