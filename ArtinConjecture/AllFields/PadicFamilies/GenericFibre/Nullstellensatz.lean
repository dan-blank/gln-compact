import ArtinConjecture.AllFields.PadicFamilies.GenericFibre.Points

set_option synthInstance.maxHeartbeats 200000
open PadicHodge IsLocalRing
open scoped TensorProduct Topology
noncomputable section
namespace ArtinAllFields.SL.RigidGenericFibre
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {A σ : Type} [CommRing A] [Algebra (OE E) A]
  [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [Fintype σ]

namespace Aux

variable (E A) in
def toFn : A →+* Fn E A := (Algebra.TensorProduct.includeRight : A →ₐ[OE E] Fn E A).toRingHom

@[simp] theorem ev_toFn (x : Pts E A) (a : A) : ev x (toFn E A a) = x a := one_mul _

theorem toFn_algebraMap (o : OE E) : toFn E A (algebraMap _ _ o) = algebraMap (Qp p) _ o.val :=
  (Algebra.TensorProduct.includeRight : A →ₐ[OE E] Fn E A).commutes o

theorem tmul_eq (c : Qp p) (a : A) : (c ⊗ₜ a : Fn E A) = algebraMap _ _ c * toFn E A a := by
  change _ = (c ⊗ₜ[OE E] (1 : A)) * (1 ⊗ₜ a)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

@[elab_as_elim] theorem fn_induction {P : Fn E A → Prop} (c : Fn E A) (mul : ∀ (c : Qp p) a, P (algebraMap _ _ c * toFn E A a))
    (add : ∀ a b, P a → P b → P (a + b)) : P c := by
  simp only [← tmul_eq] at mul
  exact TensorProduct.induction_on c (by simpa only [TensorProduct.tmul_zero] using mul 0 0) mul add

theorem isUnit_p (T : Type) [CommRing T] [Algebra (Qp p) T] : IsUnit (p : T) := by
  simpa only [map_natCast] using (p_ne (p := p)).isUnit.map (algebraMap _ T)

theorem eventually_integral (c : Qp p) : ∀ᶠ k : ℕ in .atTop, ‖(p : Qp p) ^ k * c‖ ≤ 1 :=
  ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm_p).mul_const c).norm.eventually_le_const (by simp)

theorem fn_integral (c : Fn E A) : ∀ᶠ k : ℕ in .atTop, (toFn E A).IsIntegralElem ((p : Fn E A) ^ k * c) := by
  induction c using fn_induction with
  | add a b ha hb => filter_upwards [ha, hb] with k ha hb; rw [mul_add]; exact ha.add _ hb
  | mul c a =>
    filter_upwards [eventually_integral c] with k h
    obtain ⟨q, monic, hq⟩ := LocalLiftingRing.integral_of_norm (E := E) h
    rw [← mul_assoc, ← map_natCast (algebraMap (Qp p) _), ← map_pow, ← map_mul]
    refine .mul _ ⟨_, monic.map ((algebraMap (OE E) A).comp (integerRingCopyEquiv E).toRingHom), ?_⟩ (RingHom.isIntegralElem_map _)
    rw [Polynomial.eval₂_map, show (toFn E A).comp ((algebraMap (OE E) A).comp (integerRingCopyEquiv E).toRingHom) =
      (algebraMap (Qp p) _).comp (algebraMap _ _) from RingHom.ext fun o => toFn_algebraMap _, ← Polynomial.hom_eval₂, hq, map_zero]

section
variable {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (u : IsUnit (p : T))
  (int : ∀ c, ∀ᶠ k : ℕ in .atTop, f.IsIntegralElem ((p : T) ^ k * c))
include u int

theorem exists_multiple (P : Ideal T) [P.IsPrime] {c : T} (hc : c ∉ P) : ∃ a, f a ∈ P ⊔ Ideal.span {c} ∧ f a ∉ P := by
  algebraize [f]
  obtain ⟨k, h⟩ := (int c).exists
  exact SetLike.exists_of_lt (Ideal.comap_lt_comap_of_integral_mem_sdiff (R := R) (I := P) le_sup_left
    ⟨Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self c)), mt (P.unit_mul_mem_iff_mem (u.pow k)).1 hc⟩ h)

theorem exists_dvd (dom : IsDomain T) {c : T} (hc : c ≠ 0) : ∃ a, a ≠ 0 ∧ c ∣ f a :=
  (exists_multiple f u int ⊥ hc).imp fun a h => ⟨fun e => h.2 (by simp [e]), Ideal.mem_span_singleton.1 (by simpa using h.1)⟩

end

theorem mem_of_fixed {t : Qp p} (h : ∀ γ : Qp p →ₐ[OE E] Qp p, γ t = t) : t ∈ E :=
  (InfiniteGalois.fixedField_fixingSubgroup E).le fun γ => h ⟨γ.1.toRingHom, fun o => γ.2 ⟨_, o.2.1⟩⟩

theorem eq_zero_of_conjugates {ι : Type} {b : ι → Qp p} (li : LinearIndependent (OE E) b) [Finite ι] (s : Finset ι) (t : ι → Qp p)
    (h : ∀ γ : Qp p →ₐ[OE E] Qp p, ∑ i ∈ s, b i * γ (t i) = 0) : ∀ i ∈ s, t i = 0 := by
  classical
  induction s using Finset.strongInduction generalizing t with | H s ih =>
  intro j hj
  by_contra ne
  have h' (γ : Qp p →ₐ[OE E] Qp p) : ∑ i ∈ s, b i * γ (t i / t j) = 0 := by
    simp only [map_div₀, ← mul_div_assoc, ← Finset.sum_div, h, zero_div]
  have mem (i) (hi : i ∈ s) : t i / t j ∈ E := mem_of_fixed fun δ => by
    obtain rfl | ij := eq_or_ne i j
    · rw [div_self ne, map_one]
    refine sub_eq_zero.1 (ih _ (Finset.erase_ssubset hj) (fun i => δ (t i / t j) - t i / t j) (fun γ => ?_) i (by simp [ij, hi]))
    rw [Finset.sum_erase _ (by simp [div_self ne])]
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, ← γ.comp_apply, h', sub_self]
  obtain ⟨k, hk⟩ := (Filter.eventually_all.2 fun i => eventually_integral (t i / t j)).exists
  choose! o ho using fun i hi => (⟨⟨_, mul_mem (pow_mem (natCast_mem E p) k) (mem i hi), hk i⟩, rfl⟩ :
    ∃ o : OE E, o.val = (p : Qp p) ^ k * (t i / t j))
  have z := linearIndependent_iff'.1 li s o (by
    rw [← mul_zero ((p : Qp p) ^ k), ← h' (.id _ _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => show (o i).val * _ = _ by rw [ho i hi, AlgHom.id_apply]; ring) j hj
  exact mul_ne_zero (pow_ne_zero k p_ne) (div_ne_zero ne ne) ((ho j hj).symm.trans (congrArg Subtype.val z))

theorem exists_repr {R M N : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M]
    [Module.IsTorsionFree R M] [AddCommGroup N] [Module R N] (c : M ⊗[R] N) :
    ∃ (n : ℕ) (b : Fin n → M) (a : Fin n → N), LinearIndependent R b ∧ c = ∑ i, b i ⊗ₜ a i := by
  obtain ⟨P, _, h⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite {c} (Set.finite_singleton c)
  obtain ⟨c, rfl⟩ := h rfl
  obtain ⟨a, rfl⟩ := TensorProduct.eq_repr_basis_left (Module.finBasis R P) c
  exact ⟨_, _, a, (Module.finBasis R P).linearIndependent.map' P.subtype P.ker_subtype, by simp [Finsupp.sum_fintype]⟩

end Aux
open Aux

theorem Formal.Irred.exists_dvd {X : Formal p} (h : X.Irred) {c : X.Fn} (hc : c ≠ 0) : ∃ a : X.A, a ≠ 0 ∧ c ∣ 1 ⊗ₜ a := 
  Aux.exists_dvd (toFn X.E X.A) (isUnit_p _) fn_integral h hc

end ArtinAllFields.SL.RigidGenericFibre
