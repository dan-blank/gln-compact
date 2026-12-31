import GaussianModel.SteinbergForms.Definite.FarClasses.Frobenius

noncomputable section
namespace SteinbergForms.Definite.Far
open GaussianFoundations Filter Topology Matrix Crossing Actual Module Submodule MeasureTheory ComplexConjugate

theorem finrank_span_le {H W X Y : Type} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] {d r : ℕ}
    (count : finrank ℂ H ≤ d * (r + 1)) (y : Fin (r + 1) → W → H) (l : Fin (r + 1) → H →ₗ[ℂ] X) (zero : ∀ i j g, i ≠ j → l i (y j g) = 0)
    (low : ∀ j, d ≤ finrank ℂ (span ℂ (.range (l j <| y j ·)))) (m : H →ₗ[ℂ] Y) : finrank ℂ (span ℂ (.range (m <| y 0 ·))) ≤ d := by
  let L := LinearMap.pi fun i : Fin r => l i.succ
  let V (i : Fin r) := span ℂ (.range (l i.succ <| y i.succ ·))
  have eq (i) : V i = (span ℂ (.range (y i.succ))).map (l i.succ) := by rw [map_span, ← Set.range_comp]; rfl
  have fin (i) : FiniteDimensional ℂ (V i) := eq i ▸ inferInstance
  have range : (LinearMap.piMap (V · |>.subtype)).range ≤ L.range := by
    rintro _ ⟨v, rfl⟩
    rw [← Finset.univ_sum_single (LinearMap.piMap _ v)]
    refine sum_mem fun i _ => (span_le (p := L.range.comap (.single ℂ (fun _ => X) i))).2 ?_ (v i).2
    rintro _ ⟨g, rfl⟩
    exact ⟨y i.succ g, funext fun j => by by_cases h : j = i <;> simp [L, h, zero]⟩
  replace range := finrank_mono range
  rw [LinearMap.finrank_range_of_inj (Function.Injective.piMap fun _ => Subtype.val_injective), finrank_pi_fintype] at range
  have sum := Finset.univ.card_nsmul_le_sum (fun i => finrank ℂ (V i)) d fun i _ => low _
  have ker := finrank_mono (show span ℂ (.range (y 0)) ≤ L.ker from span_le.2 (Set.range_subset_iff.2 fun g => funext fun i => zero _ _ g i.succ_ne_zero))
  have map := finrank_map_le m (span ℂ (.range (y 0)))
  rw [map_span, ← Set.range_comp] at map
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at sum
  exact map.trans (by linarith [L.finrank_range_add_finrank_ker])

variable [Datum]

theorem det_meanProduct_ne_zero {J : Type} [Fintype J] [DecidableEq J] {a φ : J → _} (f : ∀ j, IsForm (a j) (φ j)) (i : LinearIndependent ℂ fun j (g : NormOneGroup D FullAdeleRing) => φ j g) :
    (of fun i j => corr (φ i) (φ j) 1 1).det ≠ 0 := fun z => by
  obtain ⟨c, ne, z⟩ := exists_mulVec_eq_zero_iff.2 z
  have cont (j) := (f j).continuous
  refine ne (funext (Fintype.linearIndependent_iff.1 i c (funext fun x => by_contra fun ne => ?_)))
  refine (formMeanProduct_self_re_pos (φ := fun g => ∑ j, c j * φ j g) (x := x) (h := 1) (by fun_prop) (by simp [(f _).left]) (by simpa using ne)).ne' ((congrArg Complex.re ?_).trans Complex.zero_re)
  rw [← dotProduct_zero (star c), ← z]
  simp only [corr, dotProduct, mulVec, of_apply, map_sum, Finset.sum_mul_sum, ← integral_mul_const]
  simp only [Finset.mul_sum, ← integral_const_mul, ← Finset.sum_product']
  rw [integral_finsetSum _ fun _ _ => integrable_prob (by fun_prop)]
  congr! 3; simp; ring

variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} {U : Wide} {H : Classes U C} {𝓘 : Pool U} {e : LeafGroup → ℝ} {Λ : LanglandsGroupTheory.Labels C.N F}

theorem interpolates_mul {θ a} (h : Interpolates Λ θ a) (c : ℂ) : Interpolates Λ (θ · * c) (a · * c) :=
  have ⟨d, a, b, e⟩ := h.1.finite
  ⟨⟨h.1.continuous.mul_const c, d, a, (b · · * c), by simp [e, Finset.sum_mul, mul_assoc]⟩, h.2.mono fun _ h p => (h p).imp fun _ => .imp_right fun h g => congr($(h g) * c)⟩

end SteinbergForms.Definite.Far
