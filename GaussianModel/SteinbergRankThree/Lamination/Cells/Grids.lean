import GaussianModel.SteinbergRankThree.Lamination.Cells.Frame

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology MeasureTheory Finset Cuts

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

local instance : DistribMulAction Gt (Profile 𝔾) := Divisor.instDistribMulActionCarrier (G := 𝔾)

variable (K) in
theorem exists_card_mul_area_le_excess (R : ℕ) : ∃ R' : ℕ, ∃ C > (0 : ℝ), ∀ {ι : Type} [Fintype ι] {y : ι → Hs} {Y} {d : ℕ},
    (∀ k, Y k ⊆ region Hs R ∧ ∃ r > 0, disc (y k) r = Y k) → Separates y Y d → 0 < d → ∀ T ∈ frames K, ∀ ψ : Profile 𝔾,
    LeafSeparated R R' (Function.support ψ) → C * d * ψ.peak ≤ T.width →
      T.unit * (Fintype.card ι * ψ.area) ≤ exc T.space (univ.inf fun k => T.K (point (y k)) ψ) := by
  obtain ⟨R', C, c, h⟩ := exists_rdim_sections_inf_iInf_cellKer K R
  have r := rate_pos
  refine ⟨R', rate * C, by positivity, ?_⟩
  rintro ι _ y Y d hY sep d0 _ ⟨F, g, rfl⟩ ψ sp (wide : _ ≤ rate * F.w)
  rw [← ψ.area_translate (g := g)]
  refine le_of_tendsto (((tendsto_below _).const_mul _).const_mul _) (eventually_mem_nhdsWithin.mono fun ε p => ?_)
  have := h hY sep d0 F.label F.w _ (isSimple_below p (g • ψ))
    (fun u δ a b => sp (g⁻¹ * u) δ (support_below a :) (by rw [mul_assoc]; exact (support_below b :)))
    fun u => le_of_mul_le_mul_left (by grw [below_le p, Divisor.le_peak, Divisor.peak_translate]; linarith) r
  have i : F.source.space ⊓ (univ.inf fun k => (F.frame.translate g).K (point (y k)) ψ) ≤
      F.source.sub (⨅ k, F.label.cellKer (point (y k)) (below ε (g • ψ : Profile 𝔾))) := by
    rw [F.source.sub_iInf fun _ => full_cellKer .., inf_univ_eq_iInf]
    exact inf_le_inf_left _ (iInf_mono fun k => F.source.sub_mono (cellKer_anti (below_le p _)))
  change F.label.cellUnit * _ ≤ exc F.source.space _
  refine le_trans ?_ ((excess_inf_le₂ _ F.source.space _).trans_eq (add_eq_right.2 (excess_self₃ _)))
  grw [i, ← F.source.sub_top, F.excess_sub_eq le_top, this]; simp [mul_left_comm]

end SteinbergRankThree.Lam
