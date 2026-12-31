import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionCount
import AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.EndomorphismMatrices
import AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero

universe u

namespace PadicSections
namespace V

open B

section GenA

variable {k F K F' : Type u} [Field k] [Field F] [Field K] [Field F'] [Algebra k F]
  [Algebra k K] [Algebra K F'] [Algebra F F'] [Algebra k F'] [IsScalarTower k K F']
  [IsScalarTower k F F']

omit [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F'] in
theorem linearIndependent_algebraMap_of_constantExt (hE : IsConstantFieldExtension k F K F') {n : ℕ} (b : Fin n → F)
    (hb : LinearIndependent k b) : LinearIndependent K (fun i => algebraMap F F' (b i)) := by
  classical
  set s : Finset F := Finset.univ.image b with hs
  have hinj := hb.injective
  have hsurj : Function.Surjective (fun i : Fin n => (⟨b i, by simp [hs]⟩ : s)) := by
    rintro ⟨x, hx⟩
    simp only [hs, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ⟨i, rfl⟩
  let e : Fin n ≃ s := Equiv.ofBijective _ ⟨fun i j h => hinj (congrArg Subtype.val h), hsurj⟩
  have h1 : LinearIndependent k (fun x : s => (x : F)) := by
    rw [← linearIndependent_equiv e]
    exact hb
  have h2 := hE.2 s h1
  rw [← linearIndependent_equiv e] at h2
  exact h2

theorem exists_eq_sum_linearIndependent_const_mul {y : F'} (hy : y ∈ Submodule.span K (Set.range (algebraMap F F'))) :
    ∃ (n : ℕ) (a : Fin n → K) (b : Fin n → F), LinearIndependent k a ∧
      y = ∑ i, algebraMap K F' (a i) * algebraMap F F' (b i) := by
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.mp hy
  choose c hc using fun i => (g i).2
  let W := Submodule.span k (Set.range f)
  have : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range f)
  let e := Module.finBasis k W
  have hmem : ∀ i, f i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank k W, fun l => (e l : K),
    fun l => ∑ i, (e.repr ⟨f i, hmem i⟩ l) • c i, ?_, ?_⟩
  · exact e.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · have hfi : ∀ i, algebraMap K F' (f i) =
        ∑ l, algebraMap k F' (e.repr ⟨f i, hmem i⟩ l) * algebraMap K F' (e l) := by
      intro i
      have h := e.sum_repr ⟨f i, hmem i⟩
      have h2 := congrArg (fun w : W => algebraMap K F' (w : K)) h
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    rw [← hfg]
    simp only [Algebra.smul_def, ← hc, hfi, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← IsScalarTower.algebraMap_apply k F F']
    ring

omit [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F'] in
theorem mem_span_of_mem_adjoin_of_mul_closed (S : Set F) (hS : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (h1 : (1 : F) ∈ S)
    {y : F'} (hy : y ∈ Algebra.adjoin K (algebraMap F F' '' S)) :
    y ∈ Submodule.span K (algebraMap F F' '' S) := by
  have hy2 : y ∈ Subalgebra.toSubmodule (Algebra.adjoin K (algebraMap F F' '' S)) := hy
  rw [Algebra.adjoin_eq_span] at hy2
  have hcl : (Submonoid.closure (algebraMap F F' '' S) : Set F') = algebraMap F F' '' S := by
    let T : Submonoid F' := { carrier := algebraMap F F' '' S
                              mul_mem' := by
                                rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
                                exact ⟨a * b, hS a ha b hb, map_mul _ _ _⟩
                              one_mem' := ⟨1, h1, map_one _⟩ }
    exact congrArg (fun M : Submonoid F' => (M : Set F')) (Submonoid.closure_eq T)
  rw [hcl] at hy2
  exact hy2

omit [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F'] in
theorem exists_eq_div_of_mem_span_range (hE : IsConstantFieldExtension k F K F') (f : F') :
    ∃ y z : F', y ∈ Submodule.span K (Set.range (algebraMap F F')) ∧
      z ∈ Submodule.span K (Set.range (algebraMap F F')) ∧ z ≠ 0 ∧ f = y / z := by
  have hf : f ∈ (IntermediateField.adjoin K (Set.range (algebraMap F F'))).toSubfield := by
    rw [hE.1]; trivial
  rw [IntermediateField.adjoin_toSubfield, Subfield.mem_closure_iff] at hf
  obtain ⟨y, hy, z, hz, rfl⟩ := hf
  have hle : Subring.closure (Set.range (algebraMap K F') ∪ Set.range (algebraMap F F')) ≤
      (Algebra.adjoin K (algebraMap F F' '' Set.univ)).toSubring := by
    refine Subring.closure_le.mpr ?_
    rintro x (⟨c, rfl⟩ | ⟨b, rfl⟩)
    · exact Subalgebra.algebraMap_mem _ c
    · exact Algebra.subset_adjoin ⟨b, trivial, rfl⟩
  have hsp : ∀ w ∈ Subring.closure (Set.range (algebraMap K F') ∪ Set.range (algebraMap F F')),
      w ∈ Submodule.span K (Set.range (algebraMap F F')) := by
    intro w hw
    have := mem_span_of_mem_adjoin_of_mul_closed (K := K) (F' := F') Set.univ (fun _ _ _ _ => trivial) trivial (hle hw)
    simpa using this
  by_cases hz0 : z = 0
  · refine ⟨0, 1, Submodule.zero_mem _, Submodule.subset_span ⟨1, map_one _⟩, one_ne_zero, ?_⟩
    simp [hz0]
  · exact ⟨y, z, hsp y hy, hsp z hz, hz0, rfl⟩

end GenA

section GenB

open scoped Pointwise

variable {k F K F' : Type u} [Field k] [Field F] [Field K] [Field F'] [Algebra k F]
  [Algebra k K] [Algebra K F'] [Algebra F F'] [Algebra k F'] [IsScalarTower k K F']
  [IsScalarTower k F F']

theorem one_not_mem_span_maximalIdeal_image₂ (hE : IsConstantFieldExtension k F K F') (P : HPlace k F) :
    (1 : F') ∉ Submodule.span K (algebraMap F F' '' {b | P.1.valuation b < 1}) := by
  intro h
  obtain ⟨m, c, g, hcg⟩ := Submodule.mem_span_set'.mp h
  choose b hb hgb using fun i => (g i).2
  let W : Submodule k F := Submodule.span k (Set.range b)
  have hW : W ≤ P.max := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hb i)
  have : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range b)
  let e := Module.finBasis k W
  let v : Fin (Module.finrank k W) → F := fun l => (e l : F)
  have hv : LinearIndependent k v := e.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have h1 : (1 : F) ∉ Submodule.span k (Set.range v) := by
    intro h1
    have hle : Submodule.span k (Set.range v) ≤ P.max := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨l, rfl⟩; exact hW (e l).2
    have h2 := hle h1
    change P.1.valuation 1 < 1 at h2
    simp at h2
  have hli : LinearIndependent k (Fin.cons (1 : F) v : Fin (_ + 1) → F) :=
    linearIndependent_finCons.mpr ⟨hv, h1⟩
  have hli' := linearIndependent_algebraMap_of_constantExt hE _ hli
  have hcons : (fun i => algebraMap F F' ((Fin.cons (1 : F) v : Fin (_ + 1) → F) i)) =
      (Fin.cons (1 : F') (fun l => algebraMap F F' (v l)) : Fin (_ + 1) → F') := by
    funext i
    cases i using Fin.cases <;> simp
  rw [hcons] at hli'
  have hspan : ∀ x ∈ W, algebraMap F F' x ∈
      Submodule.span K (Set.range (fun l => algebraMap F F' (v l))) := by
    intro x hx
    have h := e.sum_repr ⟨x, hx⟩
    have h2 := congrArg (fun w : W => algebraMap F F' (w : F)) h
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum] at h2
    rw [← h2]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k F F',
      IsScalarTower.algebraMap_apply k K F', ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hone : (1 : F') ∈ Submodule.span K (Set.range (fun l => algebraMap F F' (v l))) := by
    rw [← hcg]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [← hgb i]
    exact hspan _ (Submodule.subset_span ⟨i, rfl⟩)
  exact (linearIndependent_finCons.mp hli').2 hone

theorem exists_valuationSubring_over_place₂ (hE : IsConstantFieldExtension k F K F') (P : HPlace k F) :
    ∃ Q : ValuationSubring F', (∀ c : K, algebraMap K F' c ∈ Q) ∧
      ∀ b : F, algebraMap F F' b ∈ Q ↔ b ∈ P.1 := by
  classical
  let S : Set F := {b | b ∈ P.1}
  let A : Subring F' := (Algebra.adjoin K (algebraMap F F' '' S)).toSubring
  let I : Ideal A :=
    Ideal.span {x : A | ∃ b : F, P.1.valuation b < 1 ∧ (x : F') = algebraMap F F' b}
  have hImem : ∀ x ∈ I,
      (x : F') ∈ Submodule.span K (algebraMap F F' '' {b | P.1.valuation b < 1}) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨b, hb, hxb⟩ := h
      rw [hxb]; exact Submodule.subset_span ⟨b, hb, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have ha : (a : F') ∈ Submodule.span K (algebraMap F F' '' S) :=
        mem_span_of_mem_adjoin_of_mul_closed S (fun x hx y hy => P.1.mul_mem x y hx hy) P.1.one_mem a.2
      have hmul := Submodule.mul_mem_mul ha hx
      rw [Submodule.span_mul_span] at hmul
      have hsub : algebraMap F F' '' S * algebraMap F F' '' {b | P.1.valuation b < 1} ⊆
          algebraMap F F' '' {b | P.1.valuation b < 1} := by
        rintro _ ⟨_, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
        refine ⟨b * c, ?_, map_mul _ _ _⟩
        show P.1.valuation (b * c) < 1
        rw [map_mul]
        exact mul_lt_of_le_one_of_lt ((P.1.valuation_le_one_iff b).2 hb) hc
      have := Submodule.span_mono hsub hmul
      simpa using this
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ I := htop ▸ Submodule.mem_top
    have h2 := hImem 1 h1
    exact one_not_mem_span_maximalIdeal_image₂ hE P (by simpa using h2)
  obtain ⟨B, hAB, hnon⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨B, fun c => hAB (Subalgebra.algebraMap_mem _ c),
    fun b => ⟨fun hb => ?_, fun hb => hAB (Algebra.subset_adjoin ⟨b, hb, rfl⟩)⟩⟩
  by_contra hbP
  have hb0 : b ≠ 0 := fun h => hbP (h ▸ P.1.zero_mem)
  have h1b : 1 < P.1.valuation b := by
    rw [← not_le, P.1.valuation_le_one_iff]; exact hbP
  have hinv : P.1.valuation b⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1b
  have hx : algebraMap F F' b⁻¹ ∈ B.nonunits := by
    apply hnon
    refine ⟨⟨algebraMap F F' b⁻¹, Algebra.subset_adjoin ⟨b⁻¹, ?_, rfl⟩⟩,
      Ideal.subset_span ⟨b⁻¹, hinv, rfl⟩, rfl⟩
    exact (P.1.valuation_le_one_iff _).1 hinv.le
  rw [ValuationSubring.mem_nonunits_iff, map_inv₀, map_inv₀] at hx
  have h1 : B.valuation (algebraMap F F' b) ≤ 1 := (B.valuation_le_one_iff _).2 hb
  have hne : B.valuation (algebraMap F F' b) ≠ 0 := by simpa using hb0
  have h2 := (inv_lt_one₀ (zero_lt_iff.mpr hne)).mp hx
  exact absurd h1 (not_le.mpr h2)

end GenB

end V
end PadicSections
