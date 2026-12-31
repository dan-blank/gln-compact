import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Distributions.Defs
import GaussianModel.SteinbergRankThree.Coordinates.Interpolation.PrescribedJets
import GaussianModel.SteinbergRankThree.PadicHalfSpace.Functions
import GaussianModel.SteinbergRankThree.Coordinates.Values.Exchange

set_option linter.unusedSectionVars false
namespace SteinbergRankThree.Separation.Exhaust
open GaussianFoundations Maass Maass.Adic Coordinates Filter Topology Matrix MeasureTheory Set

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  {𝒜 : Adic σ F K} {z : Fin 3 → F} {U c : Set Addr} {B t w : ℝ} {x : Unit → K.M}

theorem nonempty_jets {A : Addr → ℝ} (p : 0 < A 0) (m) (i : σ) : Nonempty (jetsOf m (σ.N i) A) :=
  ⟨(0, 0), by simp [jetsOf, p, σ.N_pos]⟩

theorem exists_jetDual {S : Set Site} (s : S.Countable) (h : IsCompact U) (t : ℝ) : ∃ T : JetDual 𝒜, Disjoint S T.chart.sites ∧ ∀ u ∈ U, t ≤ T.thick u := by
  obtain ⟨f, one, -, supp, -⟩ := exists_continuous_one_zero_of_isCompact (h.insert 0) isClosed_empty (disjoint_empty _)
  have a := (IsThickness.of_support f.continuous supp).const_mul (c := max t 1) (by positivity)
  have p : 0 < max t 1 * f 0 := by simp [one (mem_insert ..)]
  have (i : σ) := (a.finite_jets (stdLevel σ i) (σ.N i)).fintype
  obtain ⟨R, d, full⟩ := 𝒜.exists_chart (ι := fun i => jetsOf (stdLevel σ i) (σ.N i) fun u => max t 1 * f u)
    (by simpa using a.poly_ncard_jets (isLevel_stdLevel σ).poly) (.of_forall fun i => nonempty_jets p _ i) s
  exact ⟨⟨_, a, p, R, full⟩, d, fun u m => by simp [one (mem_insert_of_mem _ m)]⟩

instance : (jetDualFilter 𝒜).NeBot := by
  let J := {p : Set Site × Set Addr × ℝ // p.1.Countable ∧ IsCompact p.2.1}
  have : Nonempty J := ⟨(∅, ∅, 0), by simp⟩
  have : IsDirectedOrder J := ⟨fun a b => ⟨⟨a.1 ⊔ b.1, a.2.1.union b.2.1, a.2.2.union b.2.2⟩, le_sup_left (a := a.1), le_sup_right (b := b.1)⟩⟩
  choose T h using fun p : J => exists_jetDual (𝒜 := 𝒜) p.2.1 p.2.2 p.1.2.2
  refine Tendsto.neBot (f := T) (x := atTop) ?_
  simp only [jetDualFilter, tendsto_iInf, tendsto_principal]
  exact fun S s U u t => (eventually_ge_atTop (⟨(S, U, t), s, u⟩ : J)).mono fun p l =>
    ⟨(h p).1.mono_left l.1, fun v m => l.2.2.trans ((h p).2 v (l.2.1 m))⟩

end SteinbergRankThree.Separation.Exhaust
