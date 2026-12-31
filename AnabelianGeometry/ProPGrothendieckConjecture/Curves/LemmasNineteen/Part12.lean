import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part10
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open Finset Polynomial IntermediateField Module
variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {p : ℕ} [Fact p.Prime]
variable [CharP k p]
theorem exists_pow_mul_mem_and_eq_sum_pow_prime [IsAlgClosed k] (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E] [Algebra.EssFiniteType k F] (td : Algebra.trdeg k F = 1) :
    (∀ a : F, {O : ValuationSubring F | (∀ c, algebraMap k F c ∈ O) ∧ a ∉ O}.Finite) ∧ ∀ W (s : F) (r : E →ₗ[k] k), p2L W (algebraMap F E s) r → ∀ a : F,
      (∃ n, algebraMap F E a * algebraMap F E s ^ n ∈ W) ∧ ∃ b : Fin p → E, algebraMap F E a = ∑ i, b i ^ p * algebraMap F E s ^ i.1 := by
  obtain ⟨I, v, -, -, -, v1, v2, -⟩ := MarkedExtensions₂.riemannInequality_of_subspaceExtensionStatement MarkedExtensions₂.subspaceExtensionStatement_holds k F (fg_top_iff.2 ‹_›) td
  refine ⟨fun a => ?_, fun W s r h a => ⟨?_, ?_⟩⟩
  · by_cases a0 : a = 0
    · simp [a0]
    obtain ⟨D, e, -⟩ := v2 a a0
    refine (D.support.finite_toSet.image fun x => (v x).valuationSubring).subset ?_
    rintro O ⟨o, n⟩
    obtain ⟨x, rfl⟩ := v1 O (fun e => n (e ▸ trivial)) o
    exact ⟨x, Finsupp.mem_support_iff.2 fun z => n (by simp [e, z]), rfl⟩
  · have n : s⁻¹ ∉ W.comap (algebraMap F E) := by simpa using h.s0
    obtain ⟨x, e⟩ := v1 (W.comap (algebraMap F E)) (fun e => n (e ▸ trivial)) fun c => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact h.c c
    rw [e, Valuation.mem_valuationSubring_iff, map_inv₀, not_le, one_lt_inv_iff₀] at n
    obtain ⟨m, hm⟩ := MarkedExtensions₂.exists_pow_mul_le_exp (y := v x a) n.2 0
    refine ⟨m, ?_⟩
    rw [← map_pow, ← map_mul, ← ValuationSubring.mem_comap, e]
    simpa [mul_comm] using hm
  have hp : p.Prime := Fact.out
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨S, s1, s2⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (show S.card = 1 by simpa [td] using s1.cardinalMk_eq_trdeg)
  rw [Finset.coe_singleton] at s2
  let A := (frobenius F p).fieldRange
  have hA : ∀ z : F, z ^ p ∈ A⟮t⟯ := fun z => A⟮t⟯.algebraMap_mem ⟨_, z, rfl⟩
  have top : A⟮t⟯ = ⊤ := eq_top_iff.2 fun z _ => by
    have : CharP k⟮t⟯ p := charP_of_injective_algebraMap (algebraMap k _).injective p
    have m := mem_adjoin_simple_self k⟮t⟯ z
    rw [adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable' k⟮t⟯ F z p] at m
    refine adjoin_le_subfield _ _ (K := A⟮t⟯.toSubfield) ?_ (Set.singleton_subset_iff.2 (hA z)) m
    rintro _ ⟨y, rfl⟩
    refine adjoin_le_subfield _ _ (K := A⟮t⟯.toSubfield) ?_ (Set.singleton_subset_iff.2 (mem_adjoin_simple_self A t)) y.2
    rintro _ ⟨c, rfl⟩
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
    rw [map_pow]; exact hA _
  have mo := monic_X_pow_sub_C (R := A) ⟨_, t, rfl⟩ hp.ne_zero
  have ae : aeval t (X ^ p - C (⟨_, t, rfl⟩ : A)) = 0 := by rw [map_sub, map_pow, aeval_X, aeval_C]; exact sub_self _
  have it : IsIntegral A t := ⟨_, mo, ae⟩
  have f1 := adjoin.finiteDimensional it
  have f2 := (adjoin.finrank it).trans_le (natDegree_le_natDegree (minpoly.min A t mo ae))
  rw [top] at f1 f2
  rw [finrank_top', natDegree_X_pow_sub_C] at f2
  have : FiniteDimensional A F := topEquiv.toLinearEquiv.finiteDimensional
  have li : LinearIndependent A fun i : Fin p => s ^ i.1 := Fintype.linearIndependent_iff.2 fun g e i => by
    choose b hb using fun i => (g i).2
    by_contra n
    have b0 : algebraMap F E (b i) ≠ 0 := fun z => n (Subtype.ext (by rw [← hb, (map_eq_zero _).1 z, map_zero]; rfl))
    have := h.bas (a := fun j => (algebraMap F E s)⁻¹ / algebraMap F E (b i) * algebraMap F E (b j)) (by
      simp only [mul_pow, mul_assoc, ← mul_sum, ← map_pow, ← map_mul, ← map_sum]
      rw [show ∑ j, b j ^ p * s ^ j.1 = 0 from e ▸ sum_congr rfl fun j _ => congrArg (· * _) (hb j)]
      simp) i
    exact h.s0 (by simpa [b0] using this)
  obtain ⟨g, e⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 
    ((li.span_eq_top_of_card_eq_finrank' (le_antisymm li.fintype_card_le_finrank (by simpa using f2))).ge (Submodule.mem_top (x := a)))
  choose b hb using fun i => (g i).2
  refine ⟨fun i => algebraMap F E (b i), ?_⟩
  simp only [← map_pow, ← map_mul, ← map_sum]
  exact congrArg _ (e ▸ sum_congr rfl fun j _ => congrArg (· * _) (hb j).symm)
end ProPGrothendieck.CurveTowers.S
