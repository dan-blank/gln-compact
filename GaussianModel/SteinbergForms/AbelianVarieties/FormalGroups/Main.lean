import GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Inert
import GaussianModel.SteinbergForms.AbelianVarieties.Complex.Main

noncomputable section
namespace SteinbergForms.Abelian.Torus.Power
open MvPowerSeries NumberField Matrix Formal Filter QPlace
open scoped Classical
set_option linter.unusedSectionVars false

variable {V ι κ M : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] {P : QPlace} {φ : Qbar →+* Qbar}
  [IsCMField M] {A : Torus V ι} (α : A.Power κ M) {Λ : Submodule ℤ V} [Λ.IsLattice ℚ]

theorem exists_frame {p : ℕ} (q : p.Prime) (h : ∀ x, IsIntegral ℤ x → ∀ a ∈ Λ, Λ.mkQ (α.act x a) ∈ tame Λ p) : ∃ b, α.Frame Λ p b := by
  let : Module M V := .compHom V α.act
  let I : Ideal ℤ := .span {(p : ℤ)}
  have : I.IsPrime := (Ideal.span_singleton_prime (mod_cast q.ne_zero)).2 (Nat.prime_iff_prime_int.1 q)
  let S := Algebra.algebraMapSubmonoid (𝓞 M) I.primeCompl
  have nz : S ≤ nonZeroDivisors _ := algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul _ I.primeCompl_le_nonZeroDivisors
  let R := Localization.subalgebra.ofField M S nz
  have : IsDedekindDomain R := IsLocalization.isDedekindDomain _ nz R
  have : IsPrincipalIdealRing R := IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (𝓞 M) I (by simpa [I] using q.ne_zero)
  have mem {x} : x ∈ R ↔ IntegralAt p x := by
    have c {k : ℕ} : k.Coprime p ↔ (k : ℤ) ∉ I := by simp [I, Ideal.mem_span_singleton, Int.natCast_dvd_natCast, Nat.coprime_comm, q.coprime_iff_not_dvd]
    constructor
    · rintro ⟨a, _, ⟨k, n, rfl⟩, rfl⟩
      have z : k ≠ 0 := by rintro rfl; simp at n
      obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg <;> refine ⟨k, c.2 (by simpa using n), ?_⟩ <;>
        simpa [mul_left_comm (k : M), show k ≠ 0 by omega] using! a.2
    · rintro ⟨k, n, i⟩
      have z : k ≠ 0 := by rintro rfl; simp [q.ne_one] at n
      exact ⟨⟨_, i⟩, k, ⟨k, c.1 n, by simp⟩, (eq_mul_inv_iff_mul_eq₀ (by simpa)).2 (by rw [map_natCast]; exact mul_comm ..)⟩
  let L : Submodule R V := ⟨((tame Λ p).comap Λ.mkQ.toAddMonoidHom).toAddSubmonoid, fun x a m => by
    obtain ⟨k, c, i⟩ := mem.1 x.2
    obtain ⟨l, d, m⟩ := mk_mem_tame.1 m
    obtain ⟨n, e, m⟩ := mk_mem_tame.1 (h _ i _ m)
    exact mk_mem_tame.2 ⟨n * (l * k), e.mul_left (d.mul_left c), show _ • α.act x a ∈ Λ by simpa [mul_smul, smul_comm k] using m⟩⟩
  have le : (Λ : Set V) ⊆ L := fun a m => mk_mem_tame.2 ⟨1, by simp, by simpa⟩
  have : L.IsLattice M := by
    obtain ⟨s, rfl⟩ := Submodule.IsLattice.fg (A := ℚ) (M := Λ)
    refine ⟨⟨s, (Submodule.span_le.2 (Submodule.subset_span.trans le)).antisymm fun a m => ?_⟩, Submodule.eq_top_iff'.2 fun a =>
      Submodule.span_mono le (Submodule.span_subset_span ℚ M _ (by rw [Submodule.IsLattice.span_eq_top]; trivial))⟩
    obtain ⟨k, c, m⟩ := mk_mem_tame.1 m
    have z : k ≠ 0 := by rintro rfl; simp [q.ne_one] at c
    convert Submodule.smul_mem _ (⟨(k : M)⁻¹, mem.2 ⟨k, c, by simp [z, isIntegral_one]⟩⟩ : R) (Submodule.span_subset_span ℤ R _ m) using 1
    rw [← Nat.cast_smul_eq_nsmul M]; exact (inv_smul_smul₀ (Nat.cast_ne_zero.2 z : (k : M) ≠ 0) a).symm
  obtain ⟨a, s⟩ := α.exists_basis
  let a : Module.Basis κ M V := .ofEquivFun (LinearEquiv.ofBijective (Fintype.linearCombination M a) ⟨α.combine_injective s, s⟩).symm
  have b : Module.Basis κ R L := (Module.Free.chooseBasis R L).reindex (((Module.Free.chooseBasis R L).extendOfIsLattice M).indexEquiv a)
  refine ⟨b.extendOfIsLattice M, fun a => ⟨_, (b.extendOfIsLattice M).sum_repr a⟩, fun x => ⟨fun m k => ?_, fun i =>
    L.sum_mem fun k _ => L.smul_mem ⟨_, mem.2 (i k)⟩ (by simp)⟩⟩
  rw [(b.extendOfIsLattice M).linearIndependent.eq_coords_of_eq (f := x) (g := fun k => b.repr ⟨_, m⟩ k)
    ((congrArg Subtype.val (b.sum_repr ⟨_, m⟩)).symm.trans (by rw [Submodule.coe_sum]; simp only [Module.Basis.extendOfIsLattice_apply]; rfl)) k]
  exact mem.1 (Subtype.prop _)

theorem exists_family {T : Type*} [Nonempty T] {Q : (M →+* Qbar) → T → Prop} (h : ∀ i, ∃ x, Q (α.type i) x) : ∃ c : _ → T, ∀ i, Q (α.type i) (c (α.type i)) :=
  ⟨fun σ => Classical.epsilon (Q σ), fun i => Classical.epsilon_spec (h i)⟩

variable [A.Algebraic]

theorem exists_curves (s : P.Separates M) (f : P.Frobenius 1 φ) : ∃ c, α.Curves φ P c := by
  obtain e | ⟨⟨H⟩⟩ := isEmpty_or_nonempty (α.Host P)
  · exact ⟨fun σ j => 1 / P.p ^ α.steps φ σ j, by simp, fun _ _ _ => ⟨1, by simp [P.prime.ne_zero]⟩, fun fr ⟨X⟩ => e.elim ⟨_, _, fr, X⟩⟩
  · obtain ⟨c, h⟩ := α.exists_family (Q := fun σ β => β ∈ numbers ℕ ∧ α.Top φ P σ β) (H.exists_top s f)
    exact ⟨_, H.curves s f (h · |>.2) (h · |>.1)⟩

theorem large_matrix {T : Matrix ι ι Qbar} (u : IsUnit T) : ∀ᶠ P in large, ∃ U : (Matrix ι ι P.ring)ˣ, U.1.map P.ring.subtype = T := by
  obtain ⟨T', e⟩ := u.exists_right_inv
  have a (T : Matrix ι ι Qbar) : ∀ᶠ P in large, ∃ U : Matrix ι ι P.ring, U.map P.ring.subtype = T :=
    (eventually_all.2 fun i => eventually_all.2 fun j => large_mem (T i j)).mono fun P h => ⟨fun i j => ⟨_, h i j⟩, rfl⟩
  filter_upwards [a T, a T']
  rintro P ⟨U, rfl⟩ ⟨U', rfl⟩
  exact ⟨.mkOfMulEqOne U U' (map_injective P.ring.subtype_injective (Matrix.map_mul.trans (by rw [e]; simp))), rfl⟩

theorem eventually_curves : ∃ N, ∀ P : QPlace, N ≤ P.p → ∀ φ, P.Frobenius 1 φ → ∃ c, α.Curves φ P c ∧ ∀ i, c (α.type i) 0 = 1 := by
  obtain ⟨Λ, _⟩ : ∃ Λ : Submodule ℤ V, Λ.IsLattice ℚ := let ⟨s, h⟩ := A.finite.fg_top; ⟨.span ℤ s, ⟨s, rfl⟩, by simpa⟩
  obtain ⟨b, h⟩ := α.exists_basis
  obtain ⟨N, fr⟩ := α.eventually_frame Λ h
  rw [← eventually_large]
  filter_upwards [eventually_large.2 ⟨N, fun P l => fr _ l P.prime⟩, large_separates M, large_matrix (α.isUnit_base h),
    large_of_lt (eventually_model A Λ), large_of_lt (Model.eventually_jacobian A Λ)] with P fr s ⟨U, u⟩ ⟨X⟩ j φ f
  obtain ⟨_, ⟨J, rfl⟩, j⟩ := j X
  let H := Host.mk Λ b fr X
  have l : H.lie = (U⁻¹ * J).1.map P.ring.subtype := by
    have := (α.isUnit_base h).invertible
    exact (inv_mul_eq_iff_eq_mul_of_invertible (α.base b) ..).2 (by rw [← u, ← Matrix.map_mul, ← j]; simp)
  obtain ⟨c, h⟩ := α.exists_family (Q := fun σ β => β ∈ numbers ℕ ∧ α.Top φ P σ β ∧ β 0 = 1) fun i => by
    obtain ⟨β, g, n, e⟩ := H.exists_good s f ((U⁻¹ * J)⁻¹.1 · i) i
    replace e : β 0 = ((U⁻¹ * J).1 * (U⁻¹ * J)⁻¹.1).map P.ring.subtype i i := by rw [e, l, Matrix.map_mul (L := (U⁻¹ * J).1)]; rfl
    rw [Units.mul_inv] at e
    exact ⟨β, n, H.top g fun k => by rw [l, e]; exact (P.v_le _).trans (by simp), by simp [e]⟩
  exact ⟨_, H.curves s f (h · |>.2.1) (h · |>.1), fun i => by simp [h i]⟩

include α in
variable (Λ) in
theorem eventually_flat : ∃ N, ∀ P : QPlace, N ≤ P.p → Nonempty (Model A Λ P) → ∃ X : Model A Λ P, ∀ i, X.log i - .X i ∈ deep ι Qbar P.p := by
  obtain ⟨b, h⟩ := α.exists_basis
  obtain ⟨N, fr⟩ := α.eventually_frame Λ h
  rw [← eventually_large]
  filter_upwards [eventually_large.2 ⟨N, fun P l => fr _ l P.prime⟩, eventually_large.2 α.eventually_curves, large_matrix (α.isUnit_base h)] with P fr c ⟨U, u⟩ x
  obtain ⟨φ, f⟩ := P.exists_frobenius
  obtain ⟨c, h, o⟩ := c φ f
  obtain ⟨X, n⟩ := h.exists_model fr x
  obtain ⟨Y, e, -⟩ := X.exists_change (.ofMatrix U⁻¹.1) (by rw [Germ.jacobian_ofMatrix]; exact Units.isUnit _)
    (show ((Germ.ofMatrix U⁻¹.1).map P.ring.subtype).Defined by rw [Germ.map_ofMatrix]; exact Germ.defined_ofMatrix _)
  refine ⟨Y, fun i => ?_⟩
  have : X.log i - Germ.ofMatrix (α.base b) i ∈ deep ι Qbar P.p := by
    rw [α.normal_iff.1 n, Germ.ofMatrix_comp_apply, Germ.ofMatrix_apply, ← Finset.sum_sub_distrib]
    exact sum_mem fun k _ => by simpa [o, smul_sub] using Submodule.smul_of_tower_mem _ (α.base b i k) (α.normalLog_sub_mem (φ := φ) (c := c) (P := P) k)
  replace := ((Germ.ofMatrix U⁻¹.1).map P.ring.subtype).pull_deep this
  rw [map_sub, ← Germ.comp_apply, ← e, ← Germ.comp_apply, ← u, Germ.map_ofMatrix, Germ.ofMatrix_comp, ← Matrix.map_mul, Units.mul_inv] at this
  simpa using this

end SteinbergForms.Abelian.Torus.Power
