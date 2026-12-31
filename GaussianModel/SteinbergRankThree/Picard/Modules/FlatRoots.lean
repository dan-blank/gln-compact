import GaussianModel.SteinbergRankThree.Picard.Modules.SingleFactor

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function Divisor

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {𝓛 : LeafFamily v} {h J : ℕ}
  {u : ℕ → ℝ} {β : Profile G}

theorem IsCell.fits (c : IsCell S β) {T : Frame Ω G P} {s : ℝ} (m : T ∈ S.frames) (l : s ≤ T.width) : S.Fits T (s • β) :=
  ⟨m, (tsupport_smul_subset ..).trans (c.small.trans interior_subset), by
    rw [peak_smul]; nlinarith [c.wide, max_le l T.width_pos.le, le_max_right s 0]⟩

namespace Branch.Thin

variable {b : ℕ → Branch 𝓛 J} (x : Branch.Thin u b) (k : Fin J → ℕ) {T : ℕ → Frame Ω G P}

include x

theorem width (j) : ∃ C, ∀ᶠ n in hyperfilter ℕ, (((b n).leaf j).frame (k j)).width ∈ Set.Icc 1 (C * u n) := by
  obtain ⟨c, l⟩ := x.start j
  obtain ⟨d, m⟩ := x.step j
  refine ⟨c + k j * d, ?_⟩
  filter_upwards [l, m, (x.long j).eventually_ge_atTop (k j)] with n ⟨_, _⟩ ⟨_, _⟩ l
  rw [Leaf.width_eq _ l]; constructor <;> nlinarith [(k j).cast_nonneg (α := ℝ)]

theorem peaks (C : ℝ) : ∀ᶠ n in hyperfilter ℕ, (∀ j, C * ((b n).α j).peak ≤ 1) ∧ C * ∑ j, ((b n).α j).peak ≤ 1 :=
  have t (j) := tendsto_peak_thin.comp (x.thin j)
  (eventually_all.2 fun j => ((t j).const_mul C).eventually_le_const (by simp)).and
    (((tendsto_finsetSum univ fun j _ => t j).const_mul C).eventually_le_const (by simp))

variable (top : Tendsto u (hyperfilter ℕ) atTop) (c : IsCell S β) (w : Wide v u T) (d : ∀ n, Disjoint (b n).sites (T n).sites)

include top c w d

theorem hangs : ∀ᶠ n in hyperfilter ℕ, (b n).Hangs k (T n) (u n • β) := by
  obtain ⟨L, m, -⟩ := S.exists_frame one_pos
  filter_upwards [eventually_all.2 fun j => (x.thin j).eventually (S.thin_fits m), top.eventually_ge_atTop 2,
    eventually_all.2 fun j => (x.width k j).choose_spec, x.peaks S.bound] with n f p l s
  refine ⟨w.mem n, d n, c.fits (v.subset (w.mem n)) (w.le n), fun j => ⟨v.subset (Leaf.mem ..), (f j).small, (s.1 j).trans (l j).1⟩, ?_⟩
  rw [peak_smul, max_eq_left (by linarith), x.root]; nlinarith [c.wide]

theorem size : ∃ C, ∀ᶠ n in hyperfilter ℕ, exc ((T n).space ⊓ (b n).space k) ((b n).branchRelations k (T n) (u n • β)) ≤ C * ((T n).unit * u n ^ 2 * (b n).unit) := by
  choose C l using x.width k
  obtain ⟨D, t⟩ := w.order.choose_spec.2.isBoundedUnder_le
  refine ⟨β.area * (2 + D + ∑ j, C j) ^ 2, ?_⟩
  filter_upwards [x.hangs k top c w d, top.eventually_gt_atTop 0, eventually_map.1 t, eventually_all.2 l] with n y p t l
  have := (b n).unit_pos; have := (T n).unit_pos; have := (T n).width_pos; have := S.one_le_bound
  have s := sum_le_sum (s := univ) fun j _ => (l j).2
  have wide := y.wide
  rw [div_le_iff₀ p] at t; rw [← sum_mul] at s; rw [x.root] at wide
  refine y.excess_branchRelations_le.trans <| le_of_le_of_eq (b := (T n).unit * (u n • β).area * (b n).unit * (2 + D + ∑ j, C j) ^ 2) ?_ (by simp [p.le]; ring)
  rw [x.root]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2) (by have := area_nonneg (u n • β); positivity)
  · have := sum_nonneg (s := univ) fun j _ => add_nonneg (zero_le_one.trans (l j).1) (mul_nonneg (zero_le_one.trans this) (peak_nonneg ((b n).α j)))
    have := peak_nonneg (u n • β); positivity
  · rw [div_le_iff₀ p, sum_add_distrib, ← mul_sum]; linarith

end Branch.Thin

variable (𝓛 u) in
structure ThinBranchSequence where
  I : ℕ
  b : ℕ → Branch 𝓛 I
  thin : Branch.Thin u b
  k : Fin I → ℕ

abbrev ThinBranchSequence.raise (B : ThinBranchSequence 𝓛 u) (l : Fin B.I) (e : ℕ) : ThinBranchSequence 𝓛 u := { B with k := B.k + Pi.single l e }

variable {ι Λ : Type} [Fintype ι] [DecidableEq ι]

variable (𝓛 ι Λ h u) in
structure Setup where
  β : Profile G
  M : ℕ → Sheaves v ι Λ
  d : ℕ → Λ
  t : ℕ → ℕ → Fin h → Ω.Map Unit Unit
  r : ι → ℕ → Root Ω G P
  Q : ι → ℕ → Set Site
  pos (n) : 0 < u n
  large : Tendsto u (hyperfilter ℕ) atTop
  cell : IsCell S β
  width {a} (i) : a ≤ h → ∃ w ≥ 1, ∀ n, ((M n).frame (d a) i).width = u n * w
  complex (n) : (M n).IsComplex d (t n)
  lies (i n) : (r i n).Lies v (Q i n)
  root (i n) : (r i n).frame.width = u n
  size (i) : ∃ C, ∀ᶠ n in hyperfilter ℕ, exc (r i n).source (r i n).null ≤ C * (r i n).unit
  flat (i) : IsFlat 𝓛 h u β (fun n a => (M n).frame (d (min a h)) i) (r i)
  flat_leaf {a} (i) : a ≤ h → IsFlat 𝓛 𝓛.h u β (fun n _ => (M n).frame (d a) i) (r i)
  exact (B : ι → ThinBranchSequence 𝓛 u) : (∀ n, (M n).Apart fun i => ((B i).b n).sites) →
    ∀ᶠ n in hyperfilter ℕ, (M n).ExactOn (u n • β) (fun i => (B i).b n) (fun i => (B i).k) d (t n)

namespace Setup

variable (X : Setup 𝓛 h u ι Λ)

def part (n : ℕ) (i : ι) (o : Option (ThinBranchSequence 𝓛 u)) : Part Ω G P := o.elim ((X.r i n).part (u n • X.β) (X.Q i n)) fun B => (B.b n).part B.k (u n • X.β)

def unit (n : ℕ) (i : ι) (o : Option (ThinBranchSequence 𝓛 u)) : ℝ := (X.M n).unit i * u n ^ 2 * (X.part n i o).unit

inductive Diagram : ∀ {g : ℕ}, (ℕ → Λ) → (ℕ → ℕ → Fin g → Ω.Map Unit Unit) → (ℕ → ι → Option (ThinBranchSequence 𝓛 u)) → Prop
  | own (s) : Diagram X.d X.t fun _ => s
  | leaf {a} (s i) (B : ThinBranchSequence 𝓛 u) (l) : a ≤ h →
    Diagram (fun _ => X.d a) (fun n e => ((B.b n).leaf l).op (B.k l + e)) fun e => update s i (some (B.raise l e))

variable {g : ℕ} (d : ℕ → Λ) (t : ℕ → ℕ → Fin g → Ω.Map Unit Unit) (s : ℕ → ι → Option (ThinBranchSequence 𝓛 u))

omit [Fintype ι] in
theorem frame_pos (n i) : 0 < (X.M n).unit i * u n ^ 2 := mul_pos ((X.M n).unit_eq (X.d 0) i ▸ Frame.unit_pos _) (pow_pos (X.pos n) 2)

omit [Fintype ι] in
theorem unit_pos (n i o) : 0 < X.unit n i o := mul_pos (X.frame_pos n i) (o.rec (X.lies i n).unit_pos fun _ => Branch.unit_pos _)

omit [Fintype ι] in
theorem wide {a} (l : a ≤ h) (i) : Wide v u fun n => (X.M n).frame (X.d a) i := by
  obtain ⟨w, p, e⟩ := X.width i l
  exact ⟨fun n => (X.M n).mem .., fun n => e n ▸ le_mul_of_one_le_right (X.pos n).le p, w, by linarith, by simp [e, (X.pos _).ne']⟩

variable {X d t s} [IsRich Ω]

end Setup

end

end SteinbergRankThree.Picard.Modules
