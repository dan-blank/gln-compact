import GaussianModel.FormsAsCovers.ShtukaSquare.Density.Product
import GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SectionRatio

noncomputable section

namespace FormsAsCovers.Blur.Dense
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open Set hiding mul_union
open Submodule (span subset_span)
open scoped Pointwise

variable {K F Φ I ι : Type} [OpField K] [OpField F] [OpField Φ] [Consts K F] [Consts K Φ] [Fintype ι] {d : ℕ} {Λ ε : ℝ}

local notation "δ" => UltraPower.diag late

structure Origin (X : Tower K F late Unit d) where
  Θ : AddChar ℚ F
  scalar (a) : IsScalar (Θ a)
  mem {a} : 0 ≤ a → Θ a ∈ X.scalars fun _ => a

variable {X : Tower K F late Unit d} [NeZero d]

theorem tendsto_unit [Serves K F] (X : Tower K F late Unit d) : Tendsto (fun i => (X.κ i : ℝ)) late atTop := by
  refine (atTop_basis' 1).tendsto_right_iff.2 fun b b1 => ?_
  have b0 : 0 < b⁻¹ := by positivity
  obtain ⟨t, t0, lt⟩ := (ContinuousAt.eventually_lt (x₀ := 0) (f := fun t : ℚ => X.v * (t : ℝ) ^ d / b⁻¹) (g := fun _ => 1 / 2)
    (((Rat.continuous_coe_real.pow d).const_mul _).div_const _).continuousAt (by fun_prop) (by simp [NeZero.ne])).exists_gt
  have s := X.stable (t := fun _ => t) fun _ => t0
  rw [monomial, Fintype.prod_unique] at s
  filter_upwards [(s _ b0).eventually_lt_const (min_lt_of_right_lt lt), stable_lower s (mul_pos X.v_pos (by positivity)) le_rfl (by norm_num : (3 / 4 : ℝ) < 1)] with i hi lo
  refine mem_Ici.2 <| le_of_not_ge fun l => ?_
  obtain ⟨y, r, r0, h, small⟩ := exists_of_excess_lt ((excess_mono (mul_inv_le_one_of_le₀ l (by positivity)) subset_rfl subset_rfl).trans_lt hi)
  obtain ⟨z, m, dvd⟩ := exists_sample K (X.finite (fun _ => t) i)
  rw [Submodule.span_empty, bot_sup_eq] at h
  obtain ⟨a, na, w, e⟩ := exists_of_Rk_lt (r := r + 1 / 4) (((Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2 m)).trans h).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)))
  have := (lo.trans (excess_le_norm fun s m => Submodule.mem_sup_right (dvd s m))).trans (norm_le_norm_sub_add z (MulOpposite.op a • z))
  grw [e, smul_eq, rank_mul_le_left y, rank_mul_le_right, OpHom.rank_map, MulOpposite.unop_op] at this; linarith

theorem diag_mem {a : ℚ} {c} (h : c ∈ X.scalars fun _ => a) : δ c ∈ X.𝒜 fun _ => a :=
  X.scalar_mem (c := fun _ => c) (a := real fun _ => a) (.of_forall fun _ => by rwa [approx_rat])

namespace Origin
variable (O : Origin X)

def sec (a : ℚ) : AddSubgroup (UltraPower F late) := (X.𝒜 fun _ => a).comap (.mulLeft (δ (O.Θ a)))

structure Generates (u : ι → F) : Prop where
  scalar (j) : IsScalar (u j)
  mem (j) : O.Θ 1 * u j ∈ X.scalars fun _ => 1
  le {m : ℕ} : 0 < m → X.im (δ (O.Θ (-(8 * m : ℕ)))) (fun _ => (8 * m : ℕ)) ≤ ⨆ j, X.im (δ (u j ^ (8 * m) * O.Θ (-m))) fun _ => m

variable {O} {a b : ℚ} {s t : UltraPower F late} {u : ι → F}

omit [NeZero d] in
theorem comm (a) (s : UltraPower F late) : Commute (δ (O.Θ a)) s := ((O.scalar a).map δ).commute s

theorem mul_mem (h : s ∈ O.sec a) (k : t ∈ O.sec b) : s * t ∈ O.sec (a + b) := by
  show δ (O.Θ (a + b)) * (s * t) ∈ X.𝒜 _
  rw [AddChar.map_add_eq_mul, map_mul, (comm b s).mul_mul_mul_comm, Rat.cast_add]; exact X.mul_mem h k

theorem const_mem (z : 0 ≤ a) (c : UltraPower K late) : emb _ (UltraPower F late) c ∈ O.sec a := by
  have := X.mul_mem (diag_mem (O.mem z)) (X.const_mem c)
  rwa [add_zero] at this

theorem mono (h : s ∈ O.sec a) (l : a ≤ b) : s ∈ O.sec b := by simpa using mul_mem h (const_mem (sub_nonneg.2 l) 1)

variable [Serves K F]

variable (X) in
def _root_.FormsAsCovers.Blur.Dense.Valuations.IsThick (𝓥 : Valuations K F Φ) : Prop := ∀ t > 0, ∃ γ > 0, ∃ μ > 0, ∀ t' > (0 : ℚ), ∀ᶠ i in late, ∀ Z w, Z.Finite → 𝓥.Vanishes γ Z → ‖w‖ ≤ γ →
  .ofReal (μ * t' ^ d * X.κ i ^ 2) ≤ Rk (span Kᵐᵒᵖ (tens (𝓥.y '' X.pad (fun _ => t) i) (𝓥.x '' X.pad (fun _ => t') i))) (span Kᵐᵒᵖ Z ⊔ ideal K w)

end Origin
end FormsAsCovers.Blur.Dense
