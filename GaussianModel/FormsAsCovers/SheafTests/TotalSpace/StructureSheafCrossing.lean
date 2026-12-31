import GaussianModel.FormsAsCovers.SheafTests.TotalSpace.StructureSheafComplete
import GaussianModel.FormsAsCovers.SheafTests.TotalSpace.FormalSheaf
import GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.FibreComplexes

noncomputable section

namespace FormsAsCovers.Tests
open Filter Space

theorem Space.Formally.of_complete {P : Type} {Y : Space P} {z Ω A : P → ℝ} {Q} (h : Y.Formally z Ω A Q) (dz : z ∈ Y.Div) (dA : A ∈ Y.Div) (dΩ : Ω ∈ Y.Div)
    (pA : 0 ≤ A) (ne : A ≠ 0) (pΩ : 0 ≤ Ω) (big : Below z Ω) (c : ℕ) (le : ∀ p, 0 < z p → min (A p) (Ω p) ≤ c * z p) :
    ∀ᶠ T in Y.rich, ∀ O : T.Formal z, O.IsComplete → ∃ F : T.Formal Ω, F.In (T.LiesOn (A ⊓ z)) ∧ F.cone z = T.cone A (O.cone z) ∧ Q T F := by
  obtain ⟨s, count, div, k⟩ := h
  filter_upwards [k, eventually_div dA, eventually_div dΩ, eventually_div (inf_div dA dΩ), eventually_eff (sub_mem (inf_div dA dΩ) (Y.Div.smul_mem (c : ℝ) dz)),
    Space.eventually_inf dA dz, (eventually_countable_ball count).2 fun G m => have := G.2.1; Filter.eventually_all.2 fun i => eventually_div ((div G m).1 i).1]
    with T k a o i w inf all O complete
  obtain ⟨F, x, y, e, splits⟩ := complete ⟨a, pA⟩ ne ⟨o, pΩ⟩ big i w le
  exact ⟨F, fun _ a b => inf _ (x a b) (y a b), e, k F fun G m => @splits _ G.2.1 _ (fun i => ⟨all G m i, ((div G m).1 i).2⟩) (div G m).2⟩

namespace Box
open Global Global.StructureSheafExamples Grand Grand.Limit NumberField IsDedekindDomain RamanujanBound.Statement
open FormsAsCovers.Graph (graph band step PairPlaces pair leg Realises Joined tropical)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open FormsAsCovers.Near.Cross (IsProfile Counts)

variable {n N j : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [Graph.IsGauss (Fld n)] {P : Type} [PairPlaces n P]
  {v : HeightOneSpectrum (𝓞 (Fld n))} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {α : Fin (frank n) → ℂ} {ψ ψ' ρ ρ' : ℝ → ℝ} {σ : ℝ}
  {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {J : Joined L n} (h : Realises P J.numbers (tropical n))
  (K : Charts {p : P | (pair p).chain.z = 0} (fun p => (pair p).chain) (fun p => graph (pair p).det) N)
  {Q : Sheaves {p : P | (pair p).chain.z = 0} → Prop} (q : ∀ᶠ T in (space {p : P | (pair p).chain.z = 0}).rich, Q T)

omit [NeZero n] in
theorem exists_band_le_graph (near : IsProfile ψ σ) (mem : ∀ t, ψ t ∈ Set.Icc 0 1) {p : P} (ne : band (pair p).det ψ ≠ 0) :
    ∃ t, |t - σ| ≤ 1 / 5 ∧ band (pair p).det ψ ≤ graph (pair p).det t := by
  obtain ⟨t, k⟩ : ∃ t, graph (pair p).det t * ψ t ≠ 0 := not_forall.1 fun z => ne (by simp [band, z])
  have l := near.near t (right_ne_zero_of_mul k)
  refine ⟨t, l, le_of_eq_of_le (tsum_eq_single t fun r => not_imp_comm.1 fun o => ?_) (mul_le_of_le_one_right (Graph.graph_nonneg ..) (mem t).2)⟩
  exact graph_apart (pair p).det_fixed (left_ne_zero_of_mul o) (left_ne_zero_of_mul k)
    (by rw [abs_lt]; constructor <;> linarith [abs_le.1 l, abs_le.1 (near.near r (right_ne_zero_of_mul o)), Real.log_two_gt_d9])

include h

theorem strict_ne_zero (near : IsProfile ψ σ) {f l} (ne : Near.Cross.mass K f l ≠ 0) (s : f ∈ K.atlas.smooth) (one : ∀ z, f z ≠ 0 → ψ (spot z) = 1) :
    strict N {p : P | (pair p).chain.z = 0} (fun p => (pair p).chain) (fun p => (pair p).det) ψ ≠ 0 := fun zero => ne <| by
  obtain ⟨E, b, e⟩ := Flat.mem_div_iff.1 (K.patch (K.net.chart l)).isLabel.div
  rw [Near.Cross.mass_eq K (fun _ => id) (U := 0) (.of_unit (zero_mem _)) b e fun p => by_contra fun o => ?_]
  · simp
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 o
  have pos := ((K.patch (K.net.chart l)).isLabel.nonneg p).lt_of_ne' b
  replace a : (K.net.part l * f) (K.point (K.net.chart l) p) ≠ 0 := fun z => a ((Atlas.weight_eq (K.net.part_smooth l s) pos).trans z)
  have e₁ := one _ (right_ne_zero_of_mul a)
  have e₂ := (K.of_core pos (K.net.part_core l f a)).1
  have e₃ : _ = graph (pair p.1).det (spot (K.point (K.net.chart l) p)) - _ := (K.isChart _).main pos
  obtain ⟨-, main, e₄⟩ := K.band_eq_graph_mul₂ (PairPlaces.dets P) (fun p _ => h.mem p) (ψ := ψ) pos fun t o => by
    rw [abs_lt]; constructor <;> linarith [abs_le.1 (near.near t o), abs_le.1 (near.near _ (e₁.trans_ne one_ne_zero)), Real.log_two_gt_d9]
  have := (le_max_left ..).trans (congrFun zero p).le
  rw [Tube.view_zParameter] at e₂
  rw [e₁] at e₄
  dsimp at this pos
  linarith

include q

theorem satake (two : 2 ≤ frank n) (G : Hecke.Good n N) (t : IsTame N φ) (hα : HasSatake G.v φ α) {ψ : ℝ → ℂ} (l : LocallyLipschitz ψ)
    (s : ψ.support ⊆ Metric.closedBall σ (1 / 4)) :
    letI c (p : P) := (pair p).chain
    ∃ T χ₀, IsComplexes (2 * frank n - 1) T χ₀ ∧ Q T ∧ ∃ O : T.Formal (G.Z _ c), IsStructure χ₀ G.v O ∧ ∀ a χ, T.IsTest (T.LiesOn (G.S _ c)) a χ →
      ∑ j : Fin (frank n + 1), (-1) ^ j.1 * (G.v.asIdeal.absNorm : ℝ) ^ j.1.choose 2 *
        K.net.test T (weight N φ fun s => RamanujanBound.heckeValue G.v.asIdeal.absNorm α j * ψ (s - j * Real.log G.v.asIdeal.absNorm)) (G.S _ c) χ
          (T.cone (G.Z' _ c) (O.cone (G.Z _ c))) = 0 := by
  have c := PairPlaces.chains P
  have p : Hecke.Places {p : P | (pair p).chain.z = 0} (fun p => (pair p).chain) fun p => graph (pair p).det :=
    ⟨⟨c.unit, c.bound⟩, two, fun p => c.fixed p, (·.2), fun p => h.mem p⟩
  obtain ⟨T, χ₀, true, ⟨q, angles, k⟩, O⟩ := exists_structure h two G.v (q.and ((G.hasAngles p).and (G.satake_formal p (PairPlaces.dets P) K t hα l s)))
  rw [show (fun p : {p : P | (pair p).chain.z = 0} => leg G.v p.1) = G.Z _ fun p => (pair p).chain from
    funext fun x => (congrArg (· * _) ((pair x.1).zFin_det G.v).symm).trans (G.orders p x).1] at O
  exact ⟨T, χ₀, true, q, O.imp fun O o => ⟨o, fun a χ test => k (by cases true; exact angles _ _ _ rfl) a χ test O⟩⟩

end Box
end FormsAsCovers.Tests
