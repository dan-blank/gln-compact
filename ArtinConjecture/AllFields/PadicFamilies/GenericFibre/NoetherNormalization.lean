import ArtinConjecture.AllFields.PadicFamilies.GenericFibre.Nullstellensatz
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension

set_option synthInstance.maxHeartbeats 200000
open PadicHodge IsLocalRing
open scoped TensorProduct Topology
noncomputable section
namespace ArtinAllFields.SL.RigidGenericFibre
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {A σ : Type} [CommRing A] [Algebra (OE E) A]
  [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [Fintype σ]

open Aux

theorem Aux.inc_finite {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] (le : E ≤ E') : (inc le).Finite :=
  letI := (inc le).toAlgebra
  finite_of_complete (A := OE E') (maximalIdeal (OE E))
    (Ideal.map_le_iff_le_comap.2 fun o h => (mem_maximalIdeal_integers_iff_norm_lt_one (o := inc le o)).2 ((mem_maximalIdeal_integers_iff_norm_lt_one (o := o)).1 h))
    fun P hP h => (le_maximalIdeal hP.ne_top).antisymm fun o ho =>
      Aux.algebraMap_mem (E := E') hP (by simpa only [map_natCast] using h p (mem_maximalIdeal_integers_iff_norm_lt_one.2 norm_p)) (mem_maximalIdeal_integers_iff_norm_lt_one.1 ho)

theorem Formal.disc_reduced (X : Formal p) (g : MvPowerSeries σ X.A) (h : ∀ y : Pts X.E (MvPowerSeries σ X.A), y g = 0) :
    g = 0 := MvPowerSeries.ext fun d => X.reduced _ fun x => by
  by_contra ne
  have : IsDomain (MvPowerSeries σ (Qp p)) := NoZeroDivisors.to_isDomain _
  have := RingHom.ker_isPrime (MvPowerSeries.map (σ := σ) x.toRingHom)
  obtain ⟨y, -, hy⟩ := exists_pt X.E (RingHom.ker (MvPowerSeries.map (σ := σ) x.toRingHom)) (a := g)
    (fun h => p_ne (p := p) (by simpa only [map_natCast, map_zero] using congrArg MvPowerSeries.constantCoeff (RingHom.mem_ker.1 h)))
    fun h => ne (congrArg (MvPowerSeries.coeff d) (RingHom.mem_ker.1 h))
  exact hy (h y)

theorem Aux.exists_gens {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (h : f.Finite) :
    ∃ (n : ℕ) (b : Fin n → S), ∀ s, ∃ c : Fin n → R, ∑ i, f (c i) * b i = s := by
  algebraize [f]
  obtain ⟨n, b, h⟩ := Module.Finite.exists_fin (R := R) (M := S)
  exact ⟨n, b, fun s => (Submodule.mem_span_range_iff_exists_fun R).1 (h.ge (Submodule.mem_top (x := s)))⟩

namespace Aux

variable (E A σ) in
theorem exists_taylor : ∃ θ : Fn E (MvPowerSeries σ A) →+* MvPowerSeries σ (Fn E A),
    ∀ c g d, MvPowerSeries.coeff d (θ (c ⊗ₜ g)) = c ⊗ₜ MvPowerSeries.coeff d g := by
  suffices ∀ (O K : Type) [CommRing O] [CommRing K] [Algebra O K] [Algebra O A], ∃ θ : K ⊗[O] MvPowerSeries σ A →+* MvPowerSeries σ (K ⊗[O] A),
    ∀ c g d, MvPowerSeries.coeff d (θ (c ⊗ₜ g)) = c ⊗ₜ MvPowerSeries.coeff d g from this _ _
  intro O K _ _ _ _
  exact ⟨(Algebra.TensorProduct.lift (Algebra.ofId K (MvPowerSeries σ (K ⊗[O] A)))
    (MvPowerSeries.mapAlgHom Algebra.TensorProduct.includeRight) fun _ _ => .all _ _).toRingHom,
    fun c g d => show MvPowerSeries.coeff d (algebraMap K (MvPowerSeries σ (K ⊗[O] A)) c *
      MvPowerSeries.map (Algebra.TensorProduct.includeRight : A →ₐ[O] K ⊗[O] A).toRingHom g) = _ by simp [MvPowerSeries.algebraMap_apply]⟩

theorem taylor_injective {X : Formal p} {θ : Fn X.E (MvPowerSeries σ X.A) →+* MvPowerSeries σ X.Fn}
    (hθ : ∀ c g d, MvPowerSeries.coeff d (θ (c ⊗ₜ g)) = c ⊗ₜ MvPowerSeries.coeff d g) (c)
    (h : ∀ (x : X.Pts) d, ev x (MvPowerSeries.coeff d (θ c)) = 0) : c = 0 := by
  obtain ⟨n, b, a, li, rfl⟩ := exists_repr c
  simp only [map_sum, hθ, ev_tmul] at h
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [show a i = 0 from MvPowerSeries.ext fun d => X.reduced _ fun x =>
    eq_zero_of_conjugates li _ (fun i => x (MvPowerSeries.coeff d (a i))) (fun γ => h (γ.comp x) d) i hi, TensorProduct.tmul_zero]

theorem series_domain {T : Type} [CommRing T] (h : IsDomain T) : IsDomain (MvPowerSeries σ T) := NoZeroDivisors.to_isDomain _

end Aux

theorem Formal.Irred.isDomain_disc {X : Formal p} (h : X.Irred) : IsDomain (Fn X.E (MvPowerSeries σ X.A)) := by
  obtain ⟨θ, hθ⟩ := exists_taylor X.E X.A σ
  have := series_domain (σ := σ) (T := X.Fn) h
  exact ((injective_iff_map_eq_zero θ).2 fun c z => taylor_injective hθ c fun x d => by rw [z]; exact map_zero (ev x)).isDomain θ

abbrev Formal.disc (X : Formal p) (σ : Type) [Fintype σ] : Formal p :=
  { E := X.E, A := MvPowerSeries σ X.A, reduced := X.disc_reduced }

theorem Formal.Irred.disc {X : Formal p} (h : X.Irred) : (X.disc σ).Irred := h.isDomain_disc

theorem Aux.map_mem {R : Type} [CommRing R] [IsLocalRing R] (f : R →+* A) {r : R} (h : r ∈ maximalIdeal R) : f r ∈ maximalIdeal A := by
  have := Fintype.ofFinite (ResidueField A)
  rw [← residue_eq_zero_iff]
  by_contra ne
  refine (((isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ h (Fintype.card (ResidueField A) - 1)
    (Nat.sub_pos_of_lt Fintype.one_lt_card))).map f).map (residue A)).ne_zero ?_
  simp only [map_sub, map_one, map_pow, FiniteField.pow_card_sub_one_eq_one _ ne, sub_self]

theorem finite_of_primes (φ : MvPowerSeries σ (OE E) →ₐ[OE E] A)
    (h : ∀ P : Ideal A, P.IsPrime → (p : A) ∈ P → (∀ i, φ (.X i) ∈ P) → P = maximalIdeal A) : φ.Finite := 
  letI := φ.toRingHom.toAlgebra
  finite_of_complete (maximalIdeal (MvPowerSeries σ (OE E))) (Ideal.map_le_iff_le_comap.2 fun _ => Aux.map_mem φ.toRingHom)
    fun P hP le => h P hP (by simpa only [map_natCast] using le p (p_mem E))
      fun i => le _ (by simp [MvPowerSeries.isUnit_iff_constantCoeff])

theorem Aux.dim_disc : ringKrullDim (MvPowerSeries σ (OE E)) = (Fintype.card σ + 1 : ℕ) := by
  rw [ArtinSoluble.CA.ringKrullDim_mvPowerSeries, IsPrincipalIdealRing.ringKrullDim_eq_one (OE E) fun h =>
    p_ne (p := p) (congrArg Subtype.val (Ideal.mem_bot.1 ((isField_iff_maximalIdeal_eq.1 h).le (p_mem E)))), add_comm]
  rfl

theorem Aux.injective_iff_dim {B : Type} [CommRing B] (φ : MvPowerSeries σ (OE E) →+* B) (fin : φ.Finite) :
    Function.Injective φ ↔ ringKrullDim B = (Fintype.card σ + 1 : ℕ) := by
  refine ⟨fun h => (ArtinSoluble.CA.ringKrullDim_eq_of_isIntegral φ fin.to_isIntegral h).trans dim_disc, fun h => ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun g z => by_contra fun ne => ?_
  have h₁ := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (RingHom.ker φ)) Ideal.Quotient.mk_surjective
    (mem_nonZeroDivisors_of_ne_zero ne) (Ideal.Quotient.eq_zero_iff_mem.2 z)
  rw [← ArtinSoluble.CA.ringKrullDim_eq_of_isIntegral φ.kerLift (RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk _) fin).to_isIntegral
    φ.kerLift_injective, h, dim_disc] at h₁
  norm_cast at h₁
  omega

theorem Aux.exists_params [IsDomain A] {a : A} (ne : a ≠ 0) (mem : a ∈ maximalIdeal A) : ∃ (n : ℕ) (x : Fin n → A),
    ringKrullDim A = (n + 1 : ℕ) ∧ (∀ i, x i ∈ maximalIdeal A) ∧ ∀ P : Ideal A, P.IsPrime → a ∈ P → (∀ i, x i ∈ P) → P = maximalIdeal A := by
  have : Nontrivial (A ⧸ Ideal.span {a}) := Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top mem)
  have surj := Ideal.Quotient.mk_surjective (I := Ideal.span {a})
  have := ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial _ surj
  obtain ⟨s, min, card⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal (A ⧸ Ideal.span {a}))
  choose x hx using fun i => surj (s.equivFin.symm i)
  refine ⟨_, x, ?_, fun i u => min.1.2 (Ideal.subset_span (s.equivFin.symm i).2) (hx i ▸ u.map _), fun P hP ha h => ?_⟩
  · rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ne) mem,
      ← maximalIdeal_height_eq_ringKrullDim, ← card]
    rfl
  have le := (Ideal.span_singleton_le_iff_mem P).2 ha
  have prime := Ideal.map_isPrime_of_surjective surj (I := P) (Ideal.mk_ker.le.trans le)
  have := min.2 ⟨prime, Ideal.span_le.2 fun b hb => by
    simpa only [hx, Equiv.symm_apply_apply, SetLike.mem_coe] using
      Ideal.mem_map_of_mem (Ideal.Quotient.mk (.span {a})) (h (s.equivFin ⟨b, hb⟩))⟩ (le_maximalIdeal prime.ne_top)
  exact (le_maximalIdeal hP.ne_top).antisymm fun b hb =>
    (Ideal.mem_quotient_iff_mem le).1 (this fun u => hb ((IsLocalHom.of_surjective _ surj).1 _ u))

variable (E) in
theorem exists_noether [IsDomain A] (hp : (p : A) ≠ 0) : ∃ (n : ℕ) (φ : MvPowerSeries (Fin n) (OE E) →ₐ[OE E] A),
    φ.Finite ∧ Function.Injective φ ∧ ringKrullDim A = (n + 1 : ℕ) := by
  obtain ⟨n, x, dim, mem, h⟩ := exists_params hp (p_mem E)
  obtain ⟨φ, hφ⟩ := ArtinSoluble.CA.exists_eval (R := OE E) _ x mem
  have fin := finite_of_primes φ (by simpa only [hφ] using h)
  exact ⟨n, φ, fin, (injective_iff_dim φ.toRingHom fin).2 (by rwa [Fintype.card_fin]), dim⟩

end ArtinAllFields.SL.RigidGenericFibre
