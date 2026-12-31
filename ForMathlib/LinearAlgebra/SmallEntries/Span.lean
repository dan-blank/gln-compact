import ForMathlib.Height.Linear
import ForMathlib.LinearAlgebra.Denominator.Basic
import ForMathlib.LinearAlgebra.BaseChange.RealSpan
import ForMathlib.LinearAlgebra.SmallEntries.Matrix

open Matrix

namespace Submodule

variable {ι κ : Type*}

def IsSpannedBelow (U : Submodule ℚ (ι → ℚ)) (X : ℝ) : Prop :=
  U ≤ Submodule.span ℚ {x ∈ U | ∃ a : ι → ℤ, x = (↑) ∘ a ∧ ∀ i, (|a i| : ℝ) ≤ X}

variable {U V : Submodule ℚ (ι → ℚ)} {X Y : ℝ} {σ : GrowthScale} {s : ℕ}

theorem IsSpannedBelow.exists_eq_span (hU : U.IsSpannedBelow X) :
    ∃ S : Set (ι → ℤ), (∀ a ∈ S, ∀ i, (|a i| : ℝ) ≤ X) ∧
      U = span ℚ ((fun a => ((↑) ∘ a : ι → ℚ)) '' S) := by
  refine ⟨{a | (↑) ∘ a ∈ U ∧ ∀ i, (|a i| : ℝ) ≤ X}, fun a ha => ha.2, le_antisymm ?_ ?_⟩
  · refine le_trans hU (span_mono ?_)
    rintro _ ⟨mem, a, rfl, small⟩
    exact ⟨a, ⟨mem, small⟩, rfl⟩
  · exact span_le.mpr (Set.image_subset_iff.mpr fun a ha => ha.1)

theorem IsSpannedBelow.mono (hU : U.IsSpannedBelow X) (le : X ≤ Y) : U.IsSpannedBelow Y := by
  refine le_trans hU (span_mono ?_)
  rintro x ⟨mem, a, rfl, small⟩
  exact ⟨mem, a, rfl, fun i => (small i).trans le⟩

theorem isSpannedBelow_sSup {S : Set (Submodule ℚ (ι → ℚ))} (small : ∀ U ∈ S, U.IsSpannedBelow X) :
    (sSup S).IsSpannedBelow X :=
  sSup_le fun U hU => (small U hU).trans (span_mono fun _ hx => ⟨le_sSup hU hx.1, hx.2⟩)

theorem IsSpannedBelow.sup (hU : U.IsSpannedBelow X) (hV : V.IsSpannedBelow X) :
    (U ⊔ V).IsSpannedBelow X := by
  simpa using isSpannedBelow_sSup (S := {U, V}) (by simp [hU, hV])

theorem IsSpannedBelow.map_of_forall (hU : U.IsSpannedBelow X) (f : (ι → ℚ) →ₗ[ℚ] κ → ℚ)
    (small : ∀ a : ι → ℤ, (∀ i, (|a i| : ℝ) ≤ X) →
      ∃ c : κ → ℤ, f ((↑) ∘ a) = (↑) ∘ c ∧ ∀ k, (|c k| : ℝ) ≤ Y) :
    (U.map f).IsSpannedBelow Y := by
  refine map_le_iff_le_comap.mpr (hU.trans (span_le.mpr ?_))
  rintro _ ⟨mem, a, rfl, ha⟩
  exact subset_span ⟨mem_map_of_mem mem, small a ha⟩

theorem IsSpannedBelow.sum {V : Submodule ℚ (κ → ℚ)} (hU : U.IsSpannedBelow X)
    (hV : V.IsSpannedBelow X) (nonneg : 0 ≤ X) :
    (U.comap (.funLeft ℚ ℚ Sum.inl) ⊓ V.comap (.funLeft ℚ ℚ Sum.inr)).IsSpannedBelow X := by
  let e := (LinearEquiv.sumArrowLequivProdArrow ι κ ℚ ℚ).symm.toLinearMap
  have left : (U.map (e ∘ₗ .inl ..)).IsSpannedBelow X := hU.map_of_forall _ fun a small ↦
    ⟨Sum.elim a 0, by simp [e, funext_iff], by simp [small, nonneg]⟩
  have right : (V.map (e ∘ₗ .inr ..)).IsSpannedBelow X := hV.map_of_forall _ fun a small ↦
    ⟨Sum.elim 0 a, by simp [e, funext_iff], by simp [small, nonneg]⟩
  have sup_eq := calc U.map (e ∘ₗ .inl ..) ⊔ V.map (e ∘ₗ .inr ..)
    _ = (U.prod V).map e := by rw [LinearMap.prod_eq_sup_map, map_sup, map_comp, map_comp]
    _ = U.comap (.funLeft ℚ ℚ Sum.inl) ⊓ V.comap (.funLeft ℚ ℚ Sum.inr) :=
      map_equiv_eq_comap_symm ..
  exact sup_eq ▸ left.sup right

variable [Fintype ι]

theorem IsSpannedBelow.map (hU : U.IsSpannedBelow (σ s)) (card : Fintype.card ι ≤ σ.dim s)
    {A : Matrix κ ι ℤ} (small : ∀ i j, (|A i j| : ℝ) ≤ σ s) :
    (U.map (A.map ((↑) : ℤ → ℚ)).mulVecLin).IsSpannedBelow (σ (s + 2)) :=
  hU.map_of_forall _ fun a a_small ↦ ⟨A *ᵥ a, (A.intCast_comp_mulVec a).symm, fun i ↦ by small⟩

theorem IsSpannedBelow.exists_matrix_range_mulVecLin_eq (hU : U.IsSpannedBelow X) :
    ∃ r ≤ Fintype.card ι, ∃ B : Matrix ι (Fin r) ℤ, (∀ i j, (|B i j| : ℝ) ≤ X) ∧
      (B.map (↑)).mulVecLin.range = U ∧ (B.map ((↑) : ℤ → ℚ)).mulVec.Injective := by
  obtain ⟨S, small, rfl⟩ := hU.exists_eq_span
  obtain ⟨v, mem_image, span_eq, independent⟩ :=
    exists_fun_fin_finrank_span_eq ℚ ((fun a => ((↑) ∘ a : ι → ℚ)) '' S)
  choose a mem cast_eq using mem_image
  obtain rfl := funext cast_eq
  exact ⟨_, by simpa using independent.fintype_card_le_finrank, (of a)ᵀ,
    fun i j ↦ small _ (mem j) i, (range_mulVecLin _).trans span_eq,
    mulVec_injective_iff.2 independent⟩

theorem _root_.Matrix.realSpan_range_intCast {ι κ : Type*} [Fintype κ] (B : Matrix ι κ ℤ) :
    (LinearMap.range (B.map ((↑) : ℤ → ℚ)).mulVecLin).realSpan =
      LinearMap.range (B.map ((↑) : ℤ → ℝ)).mulVecLin := by
  simp [LinearMap.range_eq_map, Submodule.realSpan_map, -Submodule.map_top, Function.comp_def]

theorem IsSpannedBelow.exists_square_matrix_span_rows_eq (hU : U.IsSpannedBelow X)
    (nonneg : 0 ≤ X) :
    ∃ A : Matrix ι ι ℤ, (∀ i j, (|A i j| : ℝ) ≤ X) ∧
      span ℚ (Set.range fun i => ((↑) ∘ A i : ι → ℚ)) = U := by
  obtain ⟨A, mem, spans⟩ := exists_span_image_le (a := 0) (ψ := fun a ↦ ((↑) ∘ a : ι → ℚ))
    (A := {a : ι → ℤ | (↑) ∘ a ∈ U ∧ ∀ i, (|a i| : ℝ) ≤ X})
    (by simp [nonneg, Function.comp_def, ← Pi.zero_def])
  refine ⟨A, fun i ↦ (mem i).2, span_eq_of_le U (Set.range_subset_iff.2 fun i ↦ (mem i).1)
    (hU.trans ((span_mono ?_).trans spans))⟩
  rintro _ ⟨hx, a, rfl, small⟩
  exact ⟨a, ⟨hx, small⟩, rfl⟩

theorem le_span_of_mem_iff_mulVec_eq_zero {K : Type*} [Field K] {U : Submodule K (ι → K)}
    {A : Matrix κ ι ℤ} (card : Fintype.card ι ≤ σ.dim s) (small : ∀ k i, (|A k i| : ℝ) ≤ σ s)
    (mem_iff : ∀ x, x ∈ U ↔ A.map (↑) *ᵥ x = 0) :
    U ≤ span K {x ∈ U | ∃ a : ι → ℤ, x = (↑) ∘ a ∧ ∀ i, (|a i| : ℝ) ≤ σ (s + 3)} := fun x hx ↦ by
  classical
  let φ := Int.castRingHom K
  obtain ⟨p, det_ne, solution⟩ := (A.map φ).exists_mulVec_adjugate_eq_zero
  let G := A.completion p
  have G_le : ∀ i j, (|G i j| : ℝ) ≤ σ s :=
    A.completion_apply_mem p (T := {a | (|a| : ℝ) ≤ σ s}) (by simp) (by simp [σ.one_le]) small
  have adjugate_le (i j) : (|G.adjugate i j| : ℝ) ≤ σ (s + 2) :=
    congr(|$((Int.castRingHom ℝ).map_adjugate G) i j|).trans_le (σ.abs_adjugate_le card G_le i j)
  have integral (j) : ((A.map φ).completion p).adjugate.col j = (↑) ∘ G.adjugate.col j := by
    rw [completion_map, ← φ.map_adjugate]
    rfl
  rw [← smul_mem_iff _ det_ne, (A.map φ).det_completion_smul p ((mem_iff x).1 hx)]
  refine sum_smul_mem _ _ fun j unit ↦ subset_span ⟨?_, _, integral j, fun i ↦ ?_⟩
  · exact (mem_iff _).2 (solution j (by simpa using unit))
  · exact (adjugate_le i j).trans (by small)

abbrev dotOrthogonal {R : Type*} [CommRing R] (N : Submodule R (ι → R)) : Submodule R (ι → R) :=
  N.orthogonalBilin (dotProductBilin R R)

theorem dotOrthogonal_dotOrthogonal_of_field {K : Type*} [Field K] (W : Submodule K (ι → K)) :
    W.dotOrthogonal.dotOrthogonal = W :=
  have symm : (dotProductBilin K K (m := ι)).IsRefl := fun x y => by simp [dotProduct_comm]
  LinearMap.BilinForm.orthogonal_orthogonal
    (symm.nondegenerate_iff_separatingLeft.2 fun x => dotProduct_eq_zero x) symm W

theorem IsSpannedBelow.dotOrthogonal (hU : U.IsSpannedBelow (σ s))
    (card : Fintype.card ι ≤ σ.dim s) : U.dotOrthogonal.IsSpannedBelow (σ (s + 3)) := by
  obtain ⟨S, small, rfl⟩ := hU.exists_eq_span
  exact le_span_of_mem_iff_mulVec_eq_zero (A := of fun a : S ↦ a.1) card (fun a ↦ small a a.2)
    fun x ↦ mem_orthogonalBilin_span.trans <|
      Set.forall_mem_image.trans (.symm (funext_iff.trans Subtype.forall))

theorem IsSpannedBelow.inf (hU : U.IsSpannedBelow (σ s)) (hV : V.IsSpannedBelow (σ s))
    (card : Fintype.card ι ≤ σ.dim s) : (U ⊓ V).IsSpannedBelow (σ (s + 6)) := by
  simpa only [orthogonalBilin_sup, dotOrthogonal_dotOrthogonal_of_field] using
    ((hU.dotOrthogonal card).sup (hV.dotOrthogonal card)).dotOrthogonal (by small)

variable [Fintype κ] {W : Submodule ℚ (κ → ℚ)} (hW : W.IsSpannedBelow (σ s))
  (card : Fintype.card ι ≤ σ.dim s) (card' : Fintype.card κ ≤ σ.dim s)
include hW card card'

theorem IsSpannedBelow.iInf_comap {J : Type*} {A : J → Matrix κ ι ℤ}
    (small : ∀ k i j, (|A k i j| : ℝ) ≤ σ s) :
    (⨅ k, W.comap ((A k).map ((↑) : ℤ → ℚ)).mulVecLin).IsSpannedBelow (σ (s + 8)) := by
  let E (k) := W.dotOrthogonal.map ((A k)ᵀ.map ((↑) : ℤ → ℚ)).mulVecLin
  have E_small (k) : (E k).IsSpannedBelow (σ (s + 5)) :=
    (hW.dotOrthogonal card').map (by small) fun i j ↦ by small [small k j i]
  have preimage (k) : W.comap ((A k).map (↑)).mulVecLin = (E k).dotOrthogonal := by
    ext z
    nth_rw 1 [← W.dotOrthogonal_dotOrthogonal_of_field]
    simp [E, dotProduct_mulVec, transpose_map]
  simp only [preimage, ← orthogonalBilin_iSup]
  exact (isSpannedBelow_sSup (Set.forall_mem_range.2 E_small)).dotOrthogonal (by small)

theorem IsSpannedBelow.comap {A : Matrix κ ι ℤ} (small : ∀ i j, (|A i j| : ℝ) ≤ σ s) :
    (W.comap (A.map ((↑) : ℤ → ℚ)).mulVecLin).IsSpannedBelow (σ (s + 8)) := by
  simpa using hW.iInf_comap card card' fun _ : Unit ↦ small

end Submodule
