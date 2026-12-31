import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.CellClass.CauchyNet

noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P]
  [MulAction G P'] {S : Surface Ω G P} {S' : Surface Ω' G P'} {v : S.Var} {v' : S'.Var} [v.Pointed] [v'.Pointed] {x : P} {x' : P'} {ζ : Profile G}
  (r : v.Rational x) (s : tsupport ζ ⊆ interior S.nhd)
include r s

omit [IsRich Ω] [v.Pointed] in
theorem cellFits {T} {t : ℝ} (m : T ∈ v.frames) (p : 0 < t) (l : S.bound * ζ.peak * t ≤ T.width) : v.CellFits T x ζ t :=
  ⟨r, m, p, v.subset m, (Divisor.tsupport_smul_subset ..).trans (s.trans interior_subset), by rw [Divisor.peak_smul, max_eq_left p.le]; linarith⟩

omit [IsRich Ω] [v.Pointed] in
theorem exists_cellFits (C : ℝ) : ∃ T, v.CellFits T x ζ 1 ∧ C ≤ T.width := by
  obtain ⟨w, p, a, b⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (S.bound * ζ.peak * 1)).and (eventually_ge_atTop C))).exists
  obtain ⟨T, m, rfl⟩ := v.exists_frame p
  exact ⟨T, cellFits r s m one_pos a, b⟩

theorem tendsto_cell {T} {t : ℝ} (m : T ∈ v.frames) (n : 0 ≤ t) (l : S.bound * ζ.peak * t ≤ T.width) :
    Tendsto (v.kernelClass T x (t • ζ)) (thin G) (𝓝 (T.width • v.H - t • v.cell x ζ)) := by
  obtain ⟨e, h⟩ := (exists_cellFits r s 0).choose_spec.1.exists_limit (s.trans interior_subset)
  have k T (m : T ∈ v.frames) (t : ℝ) (n : 0 ≤ t) (l : S.bound * ζ.peak * t ≤ T.width) :
      Tendsto (v.kernelClass T x (t • ζ)) (thin G) (𝓝 (T.width • v.H - t • e)) := by
    obtain rfl | p := n.eq_or_lt
    · unfold kernelClass
      simpa [show (0 : ℝ) • ζ = 0 by ext; simp, T.K_zero, pad] using v.tower.tendsto_pad m
    · simpa [cellTerm, p.ne'] using ((h (cellFits r s m p l)).const_smul t).const_sub (T.width • v.H)
  obtain ⟨C, c⟩ : v.IsCellClass x ζ (v.cell x ζ) := Classical.epsilon_spec ⟨e, _, k⟩
  obtain ⟨T', f, w⟩ := exists_cellFits r s (max C (S.bound * ζ.peak) * 1)
  obtain rfl : e = v.cell x ζ := by
    simpa using tendsto_nhds_unique (k T' f.mem 1 zero_le_one (le_trans (by simp) w)) (c T' f.mem 1 zero_le_one (le_trans (by simp) w))
  exact k T m t n l

end SteinbergRankThree.Surface.Var
