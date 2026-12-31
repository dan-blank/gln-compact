import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.CurveTowers.U.V Finset Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {V : ValuationSubring Ω} {a : Ω}
theorem isAlgebraic_iff_exists_eq_algebraMap [IsAlgClosed K] : IsAlgebraic K a ↔ ∃ c, a = algebraMap K Ω c :=
  ⟨fun h => (minpoly.mem_range_of_degree_eq_one K a (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h.isIntegral))).imp fun _ => Eq.symm, by rintro ⟨c, rfl⟩; exact isAlgebraic_algebraMap c⟩
theorem isPlace_comap_ringEquiv [IsAlgClosed K] (σ : Ω ≃+* Ω) (h : ∀ c, ∃ c', σ (algebraMap K Ω c) = algebraMap K Ω c') (v : IsPlaceTrivialOnConstants K V) : IsPlaceTrivialOnConstants K (V.comap σ.toRingHom) := by
  refine ⟨fun e => v.1 (eq_top_iff.2 (σ.surjective.forall.2 fun x _ => (e.ge trivial : x ∈ V.comap σ.toRingHom))), fun x i => ?_⟩
  obtain ⟨c, rfl⟩ := isAlgebraic_iff_exists_eq_algebraMap.1 i
  exact v.2 _ (isAlgebraic_iff_exists_eq_algebraMap.2 (h c))
theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₈ : V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V := V.mem_nonunits_iff.symm.trans V.mem_nonunits_iff_or
theorem place_constant_unique (v : IsPlaceTrivialOnConstants K V) {c c' : K} (h : V.valuation (a - algebraMap K Ω c) < 1) (h' : V.valuation (a - algebraMap K Ω c') < 1) : c = c' := by
  have := valuation_lt_one_iff_eq_zero_or_inv_notMem₈.1 (V.valuation.map_sub_lt h' h)
  rw [sub_sub_sub_cancel_left, ← map_sub, ← map_inv₀, map_eq_zero, sub_eq_zero] at this
  exact this.resolve_right fun n => n (v.2 _ (isAlgebraic_algebraMap _))
theorem mem_place_of_valuation_sub_lt_one (v : IsPlaceTrivialOnConstants K V) {c : K} (h : V.valuation (a - algebraMap K Ω c) < 1) : a ∈ V := by
  simpa using add_mem ((V.valuation_le_one_iff _).1 h.le) (v.2 _ (isAlgebraic_algebraMap c))
end
end ProPGrothendieck.CurveTowers.U
