import GaussianModel.Arakelov.Digits.AdmissibleFrames
import GaussianModel.Arakelov.IntegralModels.SegreEmbedding

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Arakelov.Digit
open Finset Filter RamanujanBound RamanujanBound.Variety MvPolynomial Module TensorProduct Standard
variable {k : Type} [CommRing k] {d : ℕ} (X : Variety k) [e : Standard X] [base : Base X d]

include base in
theorem exists_rough : ∃ F : Rough X, ∀ g p, ∃ m : Monomial g, F.vec g p = m.form := by
  classical
  have := base.domain; have := base.principal; have := base.flat; have := base.projective
  have inj := IsFractionRing.injective k (FractionRing k)
  obtain ⟨J, s, ker, sub, std, zero, digits⟩ := exists_section (onto (X := X))
  obtain ⟨D, ne, int⟩ := exists_denominator (u := size) (s := fun _ => s) (digits (digits_form (X := X)))
  let φ := LinearEquiv.ofInjective (mapAlgHom (σ := e.σ) (Algebra.ofId k (FractionRing k))).toLinearMap (map_injective _ inj)
  let ψ (g) := φ.symm.toLinearMap ∘ₗ (D ^ (size g + 1) • s ∘ₗ X.O.proj g).codRestrict _ fun f => int g _ (span_form (X.O.proj_mem g f))
  have eq (g f) : MvPolynomial.map (algebraMap k _) (ψ g f) = D ^ (size g + 1) • s (X.O.proj g f) :=
    congrArg Subtype.val (φ.apply_symm_apply ⟨_, int g _ (span_form (X.O.proj_mem g f))⟩)
  refine ⟨⟨fun g => .of {m : Monomial g // m.1 ∈ standard 0 J}, fun _ m => ⟨_, m.1.mem⟩, fun g m => lcoeff k m.1.1 ∘ₗ ψ g, D, ne,
    fun g => Fintype.linearIndependent_iff.2 fun c z m => ?_, fun g f => ?_, digits_form.comp fun p : Σ g, {m : Monomial g // _} => ⟨_, p.2.1⟩, fun p l h => ?_⟩,
    fun _ m => ⟨m.1, rfl⟩⟩
  · have := zero _ ((ker (∑ m, c m • monomial m.1.1 1)).2 (by simpa using! congr($z.1))) (by
      rw [map_sum]; exact sum_mem fun m _ => by rw [smul_monomial, map_monomial]; exact (monomial_mem_restrictSupport _).2 (.inl m.2))
    simpa [coeff_sum, Subtype.val_inj] using congr(($((map_eq_zero_iff _ (map_injective _ inj)).1 this)).coeff m.1.1)
  · obtain ⟨p, hp⟩ := onto (X := X) (X.O.proj g f)
    have : e.reduce (ψ g f) = D ^ (size g + 1) • X.O.proj g f := by
      rw [← hp, ← map_smul, eq_comm, ← sub_eq_zero, ← map_sub, ← ker, map_sub, eq, ← hp]
      simpa [Algebra.smul_def, mul_sub] using J.smul_of_tower_mem (D ^ (size g + 1)) (sub p)
    rw [← X.O.proj_of_mem (Submodule.smul_mem _ _ (X.O.proj_mem g f)), ← this]
    refine (Fintype.sum_of_injective _ Subtype.val_injective _ (fun m : Monomial g => (ψ g f).coeff m.1 • m.form) (fun m n => ?_) fun _ => rfl).trans ?_
    · refine smul_eq_zero_of_left (inj ?_) _
      rw [← coeff_map, eq, coeff_smul, (notMem_support_iff (p := s _)).1 fun z => n ⟨⟨m, std _ z⟩, rfl⟩]; simp
    induction ψ g f using MvPolynomial.induction_on' with
    | add _ _ a b => simp [add_smul, sum_add_distrib, a, b]
    | monomial m c =>
      rw [X.O.proj_eq_ite (reduce_mem (isWeightedHomogeneous_monomial _ m c rfl))]; split
      next h => rw [sum_eq_single ⟨m, e.degree.symm_apply_eq.1 h⟩] <;> simp +contextual [Monomial.form, ← map_smul, smul_monomial, eq_comm]
      next h => exact sum_eq_zero fun n _ => by simp [show m ≠ n.1 from fun q => h (e.degree.symm_apply_eq.2 (q ▸ n.2))]
  · exact digits_of_map base.ground ((((Digits.power D ((short_size l).add (.const 1))).smul (digits (h.proj _))).coeff (p · |>.1.1)).congr fun i => by rw [← eq, coeff_map]; rfl)

theorem exists_monomial_basis {k : Type} [Field k] (X : Variety k) [Standard X] [Base X d] : ∃ F : Frame X d, F.IsBasis ∧ ∀ g p, ∃ m : Monomial g, F.vec g p = m.form := by
  obtain ⟨F, h⟩ := exists_rough X
  let E : Frame X d := ⟨F.V, (F.vec · ·), fun g p => F.D⁻¹ ^ (size g + 1) • F.cov g p, (F.vec · · |>.2),
    fun m => by simp [mul_smul, ← smul_sum, F.sum, F.ne, X.O.proj_of_mem m], fun p s => (F.vec_digits.comp fun i => ⟨_, p i⟩).unit (short_size s),
    fun p s h => (Digits.power _ ((short_size s).add (.const 1))).mul (F.cov_digits p s h),
    fun s => (finrank_le X s).imp fun _ l i => (F.independent _).fintype_card_le_finrank.trans (l i)⟩
  exact ⟨E, fun g p q => Fintype.linearIndependent_iffₛ.1 (F.independent g) (E.cov g · (E.vec g q)) (if · = q then 1 else 0)
    (Subtype.ext (by simpa using! E.sum (E.vec_mem g q))) p, h⟩

end Arakelov.Digit
