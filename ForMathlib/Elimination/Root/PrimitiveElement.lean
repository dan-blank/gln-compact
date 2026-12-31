import ForMathlib.CommutativeAlgebra.Generators
import ForMathlib.Valuation.Ball
import ForMathlib.Elimination.Variety.Noether
import ForMathlib.Field.Transcendence.Basis
import ForMathlib.Valuation.Discrete.Order
import ForMathlib.Valuation.Gauss.Family
import ForMathlib.Elimination.Ideal.RootRelations
import ForMathlib.Field.FiniteExtension.TraceDual
import ForMathlib.Field.Transcendence.RelationDegree
later_mathlib

open Set IntermediateField

namespace Size

variable {K : Type*} [Field K] {σ : GrowthScale} {s : ℕ}

theorem _root_.Field.exists_primitive_element_coeff_le_finrank {F E ι : Type*} [Field F]
    [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E] [Fintype ι] {x : ι → E}
    (top : adjoin F (range x) = ⊤) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ Module.finrank F E) ∧ F⟮∑ i, c i * x i⟯ = ⊤ := by
  classical
  let Ω := AlgebraicClosure F
  let φ : E →ₐ[F] Ω := IsAlgClosed.lift
  let subspaces := (Finset.univ.erase φ).image fun ψ ↦ (φ.equalizer ψ).toSubmodule
  have few : subspaces.card ≤ Module.finrank F E := by
    grw [Finset.card_image_le, Finset.card_erase_le, Finset.card_univ, AlgHom.card]
  have generates : Algebra.adjoin F (range x) = ⊤ :=
    (adjoin_eq_top_iff_of_isAlgebraic fun a _ ↦ Algebra.IsAlgebraic.isAlgebraic a).1 top
  have proper : ∀ W ∈ subspaces, ∃ i, x i ∉ W := by
    refine Finset.forall_mem_image.2 fun ψ hψ ↦ ?_
    by_contra! agree
    have eq : φ = ψ := AlgHom.ext_of_adjoin_eq_top generates (forall_mem_range.2 agree)
    exact Finset.ne_of_mem_erase hψ eq.symm
  obtain ⟨c, le, avoids⟩ := exists_sum_natCast_smul_notMem x proper
  have separates (ψ : E →ₐ[F] Ω) (agree : φ (∑ i, c i * x i) = ψ (∑ i, c i * x i)) : φ = ψ := by
    by_contra ne
    have mem : (φ.equalizer ψ).toSubmodule ∈ subspaces :=
      Finset.mem_image_of_mem _ (by simpa using Ne.symm ne)
    exact avoids _ mem (by simpa [Nat.cast_smul_eq_nsmul] using agree)
  exact ⟨c, fun i ↦ (le i).trans few,
    (Field.primitive_element_iff_algHom_eq_of_eval F Ω
      (fun _ ↦ IsAlgClosed.splits _) _ φ).2 separates⟩

theorem _root_.IntermediateField.exists_primitive_element_coeff_le_finrank {F E ι : Type*} [Field F]
    [CharZero F]
    [Field E] [Algebra F E] [Fintype ι] (x : ι → E) [FiniteDimensional F (adjoin F (range x))] :
    ∃ c : ι → ℕ, (∀ i, c i ≤ Module.finrank F (adjoin F (range x))) ∧
      F⟮∑ i, c i * x i⟯ = adjoin F (range x) := by
  obtain ⟨c, le, primitive⟩ :=
    Field.exists_primitive_element_coeff_le_finrank (adjoin_range_coord_eq_top F x)
  exact ⟨c, le, by simpa [lift_adjoin_simple, lift_top] using congrArg lift primitive⟩

theorem sum_natCast_mul_mem_smallRoots {ι : Type*} [Fintype ι] {S : Set K} {y : ι → K} {c : ι → ℕ}
    (card : Fintype.card ι ≤ σ.dim s) (hy : ∀ i, y i ∈ smallRoots (σ s) S)
    (c_le : ∀ i, c i ≤ σ (s + 1)) : ∑ i, c i * y i ∈ smallRoots (σ (s + 14)) S :=
  have form : ∑ i, c i * y i ∈ smallPolyValues (σ (s + 3)) (S ∪ range y) := by small
  mem_smallRoots_of_mem_smallPolyValues_union (finite_range y) (by small) form (by small)

theorem exists_primitive_element_mem_smallRoots {F ι : Type*} [Field F] [CharZero F] [Algebra F K]
    [Fintype ι] {S : Set K} {y : ι → K} (hS : S ⊆ range (algebraMap F K))
    (card : Fintype.card ι ≤ σ.dim s) (hy : ∀ i, y i ∈ smallRoots (σ s) S) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ σ (s + 1)) ∧
      ∑ i, c i * y i ∈ smallRoots (σ (s + 14)) S ∧ F⟮∑ i, c i * y i⟯ = adjoin F (range y) := by
  obtain ⟨finite, degree⟩ := finrank_adjoin_range_le hS card hy
  obtain ⟨c, le, primitive⟩ := exists_primitive_element_coeff_le_finrank (F := F) y
  have c_le (i : ι) : c i ≤ σ (s + 1) := (le i).trans degree
  exact ⟨c, c_le, sum_natCast_mul_mem_smallRoots card hy c_le, primitive⟩

theorem union_subset_range_algebraMap_adjoin {k : Type*} [Field k] [Algebra k K] {S : Set k}
    {T : Set K} :
    algebraMap k K '' S ∪ T ⊆ range (algebraMap (adjoin k T) K) :=
  union_subset (image_subset_iff.2 fun c _ ↦ ⟨algebraMap k _ c, rfl⟩) fun x hx ↦
    ⟨⟨x, subset_adjoin _ _ hx⟩, rfl⟩

open MvPolynomial FunctionField

variable {k τ ι : Type*} [Field k] [Algebra k K] {S : Set k} {b : τ → K} {a : K}

theorem trace_mem_boundedFractions [Fintype τ] [FiniteDimensional (adjoin k (range b)) K]
    (degree : Module.finrank (adjoin k (range b)) K ≤ σ s) (hb : AlgebraicIndependent k b)
    (few : Fintype.card (Option τ) ≤ σ.dim s) {U : Set k}
    (factors : factorCoeffs (σ (s + 5)) S ⊆ smallPolyValues (σ (s + 9)) U)
    (ha : a ∈ smallRoots (σ s) (algebraMap k K '' S ∪ range b)) :
    ↑(Algebra.trace (adjoin k (range b)) K a) ∈
      boundedFractions (σ (s + 12)) (algebraMap k K '' U ∪ range b) := by
  obtain ⟨Q, irreducible, low, coeff_mem, minimal⟩ := exists_small_irreducible_relation
    (k := k) (S := S) (w := fun o : Option τ ↦ o.elim a b) (e := .refl (Option τ)) few
    (by simpa [Function.comp_def]) (by simpa [Function.comp_def] using ha)
  let P := optionEquivLeft k τ Q
  set V := algebraMap k K '' U ∪ range b
  have small (i) : aeval b (P.coeff i) ∈ smallPolyValues (σ (s + 11)) V := by
    have card : Fintype.card τ ≤ σ.dim s := le_of_add_le_left (Fintype.card_option.ge.trans few)
    have degree : (P.coeff i).totalDegree ≤ σ s :=
      (totalDegree_coeff_optionEquivLeft_le ..).trans low
    have coeff (m) : (P.coeff i).coeff m ∈ smallPolyValues (σ (s + 9)) U := by
      simpa [P, optionEquivLeft_coeff_coeff] using factors (coeff_mem _)
    exact mem_smallPolyValues_iff_exists_aeval.2
      ⟨_, mem_smallPolysOver_of_coeff (by small) (degree.trans (by small)) coeff, rfl⟩
  have root : P.eval₂ (aeval b).toRingHom a = 0 := by
    rw [← Polynomial.eval_map, ← aeval_optionElim, minimal]
  let F := adjoin k (range b)
  have next : ↑(minpoly F a).nextCoeff = aeval b P.nextCoeff * (aeval b P.leadingCoeff)⁻¹ := by
    have eq := congrArg Polynomial.nextCoeff
      (hb.map_minpoly_eq_of_irreducible (irreducible.map (optionEquivLeft k τ)) root)
    rwa [Polynomial.nextCoeff_mul_C, Polynomial.nextCoeff_map hb, Polynomial.nextCoeff_map_eq] at eq
  have second : aeval b P.nextCoeff ∈ smallPolyValues (σ (s + 11)) V := by
    rw [Polynomial.nextCoeff, apply_ite (aeval b), map_zero]
    exact ite_mem.2 ⟨fun _ ↦ zero_mem_smallPolyValues, fun _ ↦ small _⟩
  set n := Module.finrank F⟮a⟯ K
  have le : n ≤ σ s := (Nat.le_of_dvd Module.finrank_pos
    (Dvd.intro_left _ (Module.finrank_mul_finrank F F⟮a⟯ K))).trans degree
  have trace : n * -aeval b P.nextCoeff / aeval b P.leadingCoeff = Algebra.trace F K a := by
    simp [trace_eq_finrank_mul_minpoly_nextCoeff, next, n, div_eq_mul_inv, mul_assoc]
  exact boundedFractions_eq_div.ge
    ⟨_, by small, _, mem_smallPolyValues_of_le (small P.natDegree) (by omega), trace⟩

variable [CharZero k] (hσ : σ.Absorbs id)

section Generators

variable [Fintype ι] {y : ι → K} {e : τ → ι} (top : adjoin k (range y) = ⊤)
    (basis : IsTranscendenceBasis k (y ∘ e))
  (card : Fintype.card ι ≤ σ.dim s)
  (hy : ∀ i, y i ∈ smallRoots (σ s) (algebraMap k K '' S ∪ range (y ∘ e)))
include top basis card hy

omit basis [CharZero k] in
theorem finrank_le_of_adjoin_eq_top : FiniteDimensional (adjoin k (range (y ∘ e))) K ∧
    Module.finrank (adjoin k (range (y ∘ e))) K ≤ σ (s + 1) := by
  obtain ⟨finite, degree⟩ := finrank_adjoin_range_le union_subset_range_algebraMap_adjoin card hy
  rw [adjoin_eq_top_of_adjoin_eq_top k top] at finite degree
  exact ⟨topEquiv.toLinearEquiv.finiteDimensional, by simpa using degree⟩

omit basis in
theorem exists_mul_eq_sum_trace :
    ∃ θ ∈ smallRoots (σ (s + 14)) (algebraMap k K '' S ∪ range (y ∘ e)),
      ∃ H ∈ smallPolyValues (σ (s + 21)) (algebraMap k K '' S ∪ range y), H ≠ 0 ∧ ∃ q : ℕ → K,
        (∀ j, q j ∈ smallPolyValues (σ (s + 19)) (algebraMap k K '' S ∪ range y)) ∧
        ∀ f, H * f = ∑ i : Fin (σ (s + 16) + 1),
          Algebra.trace (adjoin k (range (y ∘ e))) K (f * θ ^ (i : ℕ)) * q i := by
  let F := adjoin k (range (y ∘ e))
  set G := algebraMap k K '' S ∪ range (y ∘ e)
  have constants : G ⊆ range (algebraMap F K) := union_subset_range_algebraMap_adjoin
  obtain ⟨θ, form, small, primitive⟩ : ∃ θ ∈ smallPolyValues (σ (s + 3)) (range y),
      θ ∈ smallRoots (σ (s + 14)) G ∧ F⟮θ⟯ = ⊤ := by
    obtain ⟨c, c_le, small, primitive⟩ := exists_primitive_element_mem_smallRoots constants card hy
    exact ⟨_, by small, small, primitive.trans (adjoin_eq_top_of_adjoin_eq_top k top)⟩
  have := (finrank_le_of_adjoin_eq_top top card hy).1
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨p, hp, root, simple : p.derivative.eval θ ≠ 0⟩ := exists_isRoot_derivative_ne_zero small
  have coeff (j) : p.coeff j ∈ smallPolyValues (σ (s + 16)) G :=
    polynomial_coeff_mem_smallPolyValues hp j
  have degree : p.natDegree ≤ σ (s + 16) := natDegree_le_of_mem_smallPolyValues hp
  let q := p /ₘ (.X - .C θ)
  have factor : (.X - .C θ) * q = p := Polynomial.mul_divByMonic_eq_iff_isRoot.2 root
  have subset := range_comp_subset_range e y
  set V := algebraMap k K '' S ∪ range y
  have q_small (i) : q.coeff i ∈ smallPolyValues (σ (s + 19)) V := by
    rw [p.coeff_divByMonic_X_sub_C]
    exact sum_mem_smallPolyValues (by rw [Nat.card_Icc]; small) fun j hj ↦ by
      small [(Finset.mem_Icc.1 hj).2.trans degree]
  have low : q.natDegree < σ (s + 16) + 1 := Nat.lt_succ_of_le <|
    (Polynomial.natDegree_le_natDegree (p.degree_divByMonic_le _)).trans degree
  have H_small : q.eval θ ∈ smallPolyValues (σ (s + 21)) V := by
    rw [Polynomial.eval_eq_sum_range' low, Finset.sum_range]
    small [Fin.is_le (n := σ (s + 16))]
  refine ⟨θ, small, _, H_small, by simpa [← factor] using simple, _, q_small, fun f ↦ ?_⟩
  calc q.eval θ * f = ∑ i ∈ q.support, Algebra.trace F K (f * θ ^ i) * q.coeff i :=
        (Algebra.sum_trace_mul_coeff_eq primitive
          (fun j ↦ smallPolyValues_subset_subring constants (factor ▸ coeff j)) f).symm
    _ = _ := (Finset.sum_subset (q.supp_subset_range low) (by simp +contextual)).trans
        (Finset.sum_range _)

theorem mem_boundedFractions_of_adjoin_eq_top [Fintype τ] {U : Set k} (hU : S ⊆ U)
    (factors : factorCoeffs (σ (s + 41)) S ⊆ smallPolyValues (σ (s + 45)) U)
    (ha : a ∈ smallRoots (σ s) (algebraMap k K '' S ∪ range (y ∘ e))) :
    a ∈ boundedFractions (σ (s + 52)) (algebraMap k K '' U ∪ range y) := by
  obtain ⟨_, degree⟩ := finrank_le_of_adjoin_eq_top top card hy
  obtain ⟨θ, small, H, H_small, H_ne, q, q_small, euler⟩ := exists_mul_eq_sum_trace top card hy
  have few : Fintype.card τ ≤ σ.dim s :=
    (Fintype.card_le_of_injective e basis.1.injective.of_comp).trans card
  let t (i : Fin (σ (s + 16) + 1)) : K :=
    Algebra.trace (adjoin k (range (y ∘ e))) K (a * θ ^ (i : ℕ))
  have traces (i) : t i ∈ boundedFractions (σ (s + 48)) (algebraMap k K '' U ∪ range y) :=
    boundedFractions_mono le_rfl (by grw [range_comp_subset_range]) <| trace_mem_boundedFractions
      (by small) basis.1 (by small) factors (by small [i.is_le])
  obtain ⟨c, c_small, c_ne, clears⟩ :=
    exists_mul_mem_smallPolyValues_of_mem_boundedFractions (by small) traces
  have quotient : c * H * a = ∑ i, c * t i * q i := by simp [t, mul_assoc, euler a, Finset.mul_sum]
  exact ⟨_, by small, c * H, by small, mul_ne_zero c_ne H_ne, quotient⟩

end Generators

theorem IsSmallFamily.mem_smallFractions_of_mem_adjoin {W Y : Set K} (h : IsSmallFamily σ s S W)
    {U : Set k} (hU : S ⊆ U)
    (factors : factorCoeffs (σ (s + 51)) S ⊆ smallPolyValues (σ (s + 55)) U)
    (hY : insert a Y ⊆ W) (ha : a ∈ adjoin k Y) :
    a ∈ boundedFractions (σ (s + 62)) (algebraMap k K '' U ∪ Y) := by
  obtain ⟨haW, hYW⟩ := insert_subset_iff.1 hY
  obtain ⟨n, x, injective, rfl⟩ := (h.finite.subset hYW).fin_param
  have hxW : ∀ i, x i ∈ W := range_subset_iff.1 hYW
  have card : Fintype.card (Fin n) ≤ σ.dim s := h.card_le injective hYW
  let E := adjoin k (range x)
  let y (i) : E := ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  obtain ⟨T, free, algebraic⟩ := exists_algebraicIndependent_restrict k x
  let e : T → Fin n := (↑)
  replace algebraic : ∀ w ∈ range x, IsAlgebraic (adjoin k (range (x ∘ e))) w :=
    forall_mem_range.2 fun i ↦ isAlgebraic_adjoin_iff.2 (algebraic i)
  have basis : IsTranscendenceBasis k (y ∘ e) :=
    isTranscendenceBasis_of_forall_isAlgebraic free algebraic
  obtain ⟨_, _, parameters, few, small⟩ := h.exists_parameters
  have root (w : E) (hw : (w : K) ∈ W) :
      w ∈ smallRoots (σ (s + 10)) (algebraMap k E '' S ∪ range (y ∘ e)) := by
    have over_basis : IsAlgebraic (adjoin k (range (x ∘ e))) (w : K) :=
      (isAlgebraic_algebraMap w).of_intermediateField_adjoin algebraic
    have in_K : (w : K) ∈ smallRoots (σ (s + 10)) (algebraMap k K '' S ∪ range (x ∘ e)) :=
      mem_smallRoots_of_isAlgebraic_adjoin (image_subset_range ..) parameters few
        (hy := fun t ↦ small (hxW t)) (ha := small hw) over_basis
    rwa [← map_mem_smallRoots_iff (algebraMap E K).injective, image_union, image_image,
      ← range_comp]
  have := Fintype.ofFinite T
  have quotient : (⟨a, ha⟩ : E) ∈ boundedFractions (σ (s + 62)) (algebraMap k E '' U ∪ range y) :=
    mem_boundedFractions_of_adjoin_eq_top (adjoin_range_coord_eq_top k x) basis (card := by small)
      (hy := fun i ↦ root (y i) (hxW i)) hU factors (ha := root ⟨a, ha⟩ haW)
  have inclusion :
      MapsTo (algebraMap E K) (algebraMap k E '' U ∪ range y) (algebraMap k K '' U ∪ range x) := by
    rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    exacts [.inl ⟨c, hc, rfl⟩, .inr ⟨i, rfl⟩]
  exact map_mem_boundedFractions (algebraMap E K).injective inclusion quotient

end Size
