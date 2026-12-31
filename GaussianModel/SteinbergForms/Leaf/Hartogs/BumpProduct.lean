import GaussianModel.SteinbergForms.Leaf.Hartogs.Runge

noncomputable section
namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Finset
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open scoped NNReal Pointwise MatrixGroups Topology
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {f : Pt n → Cl} {s : Stage} {C : ℝ≥0} {k : ℝ}

theorem _root_.SteinbergForms.Leaf.vertical_log (q : ℚ) : Vertical fun z : Pt n => max (pw q) ‖Roots.log z.base‖₊ := by
  refine (Vertical.of_leading (f := fun z : Pt n => Roots.sharp Roots.unity (Roots.fn z.base)) (fun Y y => ⟨_, Roots.blur_lt_one Roots.unity_ne, fun ε e => ?_⟩) q).congr
    fun z _ => by rw [Roots.nnnorm_sharp, Roots.leg_unity]
  have o := Roots.unity_ne (K := ℂ_[ℓ]); generalize (Roots.unity : Roots ℂ_[ℓ]) = u at o
  obtain ⟨g, G, d, ⟨s, D⟩, j, H⟩ := (Family.const (A := analytic Y) (Y := Y) u).approx (norm_pos_iff.2 o) (fun _ _ => le_rfl) (f := fun z => Roots.fn z.base)
    (Algebra.subset_adjoin ⟨_, y.1.family_base, rfl⟩) e
  refine ⟨g * d⁻¹, (analytic Y).mul_mem G ⟨s, D.inv (pow_pos (nnnorm_pos.2 o) j) fun z m => NNReal.coe_le_coe.1 (by simp [(H z m).1])⟩, fun z m => ?_⟩
  rw [← nnnorm_neg]; simpa [div_eq_mul_inv] using (H z m).2

variable (L f k) in
def root : L.End := L.mul fun i => f ^ ⌈σ.N i / k⌉₊

omit [NeZero n] in
private theorem root_le (b : ∀ z, ‖f z‖₊ ≤ C) (p : 0 < k) {r : ℝ≥0} (l : 1 < r) : ∀ᶠ i in σ.𝒰, ∀ z, ‖(f ^ ⌈σ.N i / k⌉₊) z‖₊ ≤ (r * ‖f z‖₊ ^ k⁻¹) ^ σ.N i := by
  filter_upwards [σ.tendsto_N.eventually ((tendsto_pow_atTop_atTop_of_one_lt l).eventually_ge_atTop (max 1 C))] with i h z
  have o : 0 ≤ σ.N i / k := by positivity
  have u := sub_nonneg.2 (Nat.le_ceil (σ.N i / k))
  rw [Pi.pow_apply, nnnorm_pow, ← NNReal.rpow_natCast, ← sub_add_cancel (⌈_⌉₊ : ℝ) (σ.N i / k), NNReal.rpow_add_of_nonneg _ u o, mul_pow, ← NNReal.rpow_mul_natCast, inv_mul_eq_div]
  refine mul_le_mul_left ((NNReal.rpow_le_rpow ((b z).trans (le_max_right 1 C)) u).trans ((NNReal.rpow_le_rpow_of_exponent_le le_sup_left ?_).trans ((NNReal.rpow_one _).trans_le h))) _
  linarith [Nat.ceil_lt_add_one o]

omit [NeZero n] in
theorem isRow_root (m : f ∈ s.fns n) (b : ∀ z, ‖f z‖₊ ≤ C) (p : 0 < k) : IsRow s fun (i : σ) (_ : Unit) => f ^ ⌈σ.N i / k⌉₊ :=
  ⟨.of_forall fun _ _ => pow_mem m _, 2 * C ^ k⁻¹, (root_le b p one_lt_two).mono fun i h _ z => by grw [h, b]⟩

omit [NeZero n] in
theorem Fun.IsBoundedByPow.root {φ : L.Fun} {Z Y w} (h : φ.IsBoundedByPow Z Y w) (m : f ∈ s.fns n) (b : ∀ z, ‖f z‖₊ ≤ C) (p : 0 < k) :
    (L.root f k φ).IsBoundedByPow Z Y fun z => ‖f z‖₊ ^ k⁻¹ * w z := .of_forall_pos fun ε e => by
  obtain ⟨D, l⟩ := φ.exists_le
  obtain ⟨δ, d, o⟩ := exists_pos_mul_lt e (C ^ k⁻¹ * D)
  refine ((h.inf (l.mono le_top le_top fun _ _ => le_rfl)).mul (isRow_root m b p) ((root_le b p (lt_add_of_pos_right 1 d)).mono fun _ h z _ => h z)).mono (by simp) le_rfl fun z _ => ?_
  rw [Pi.mul_apply, mul_assoc, one_add_mul, Pi.inf_apply]; exact add_le_add (by grw [min_le_left]) (by grw [min_le_right, b, mul_comm, o])

end SteinbergForms.Leaf.Setting
