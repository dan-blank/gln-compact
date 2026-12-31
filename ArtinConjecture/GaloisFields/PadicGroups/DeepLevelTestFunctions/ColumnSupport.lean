import ArtinConjecture.GaloisFields.PadicGroups.WhittakerFunctions.LatticeAveraging
import ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.LowerBlockSupport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5_avg
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF} {n : ℕ}

def Bd (A : Matrix (Fin n) (Fin n) x.K) (r : ℝ) : Prop := ∀ i k, ‖A i k‖ ≤ r

theorem Bd.mul {A B : Matrix (Fin n) (Fin n) x.K} {a b : ℝ} (hA : Bd A a) (hB : Bd B b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Bd (A * B) (a * b) := fun i k => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun t _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA i t) (hB t k) (norm_nonneg _) ha

theorem Bd.add {A B : Matrix (Fin n) (Fin n) x.K} {a : ℝ} (hA : Bd A a) (hB : Bd B a) : Bd (A + B) a :=
  fun i k => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i k) (hB i k))

theorem Bd.mono {A : Matrix (Fin n) (Fin n) x.K} {a b : ℝ} (hA : Bd A a) (h : a ≤ b) : Bd A b :=
  fun i k => (hA i k).trans h

def Near (k : x.G n) (r : ℝ) : Prop := Bd (k.val - 1) r

theorem Near.mul {a b : x.G n} {r : ℝ} (ha : Near a r) (hb : Near b r) (h0 : 0 ≤ r) (h1 : r ≤ 1) : Near (a * b) r := by
  have e : (a * b).val - 1 = (a.val - 1) * (b.val - 1) + ((a.val - 1) + (b.val - 1)) := by
    rw [Units.val_mul]; noncomm_ring
  unfold Near
  rw [e]
  exact ((Bd.mul ha hb h0 h0).mono (mul_le_of_le_one_right h0 h1)).add (Bd.add ha hb)

theorem emb : Topology.IsEmbedding (Units.val : x.G n → Matrix (Fin n) (Fin n) x.K) := by
  refine Units.isEmbedding_val_mk' (f := fun A => A⁻¹) ?_ fun u => (Matrix.coe_units_inv u).symm
  intro A hA
  have hd : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).1 hA).ne_zero
  refine (continuousAt_matrix_inv A ?_).continuousWithinAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hd

theorem radius {U : Set (x.G n)} (hU : IsOpen U) (h1 : (1 : x.G n) ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : x.G n, Near k ε → k ∈ U := by
  obtain ⟨V, hV, rfl⟩ := emb.isInducing.isOpen_iff.1 hU
  let V' : Set (Fin n → Fin n → x.K) := Matrix.of ⁻¹' V
  have hV' : IsOpen V' := hV.preimage continuous_id
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV' (fun i k => (1 : Matrix (Fin n) (Fin n) x.K) i k) (by exact h1)
  refine ⟨ε / 2, half_pos hε, fun k hk => by
    have h := hb (a := fun i c => k.val i c) ?_
    · exact h
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
    intro i
    rw [pi_norm_lt_iff hε]
    exact fun c => lt_of_le_of_lt (hk i c) (half_lt_self hε)⟩

def Inv (W : x.G n → ℂ) (r : ℝ) : Prop := ∀ g k, Near k r → W (g * k) = W g

theorem int_mem {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ)
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {S : Set X} (hS : IsCompact S) (hμ : μ Sᶜ = 0) {h : X → x.G n} (hh : Continuous h)
    {c : X → ℂ} (hc : Continuous c) (hc1 : ∀ z, ‖c z‖ ≤ 1) :
    (fun g => ∫ z, c z * W (g * h z) ∂μ) ∈ σ.Wh ψ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  let f : X → σ.V := fun z => σ.π (h z) a
  have lf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_exists_open f).2 fun z => ?_
    refine ⟨(fun z' => (h z)⁻¹ * h z') ⁻¹' {g | σ.π g a = a}, (σ.smooth a).preimage (continuous_const.mul hh),
      by simp, fun z' hz' => ?_⟩
    have : σ.π ((h z)⁻¹ * h z') a = a := hz'
    show σ.π (h z') a = σ.π (h z) a
    conv_rhs => rw [← this]
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have fin : (f '' S).Finite := by
    have : CompactSpace S := isCompact_iff_compactSpace.1 hS
    rw [Set.image_eq_range]
    exact (lf.comp_continuous continuous_subtype_val).range_finite
  refine ⟨Λ, ∑ v ∈ fin.toFinset, (∫ z in f ⁻¹' {v}, c z ∂μ) • v, hΛ, funext fun g => ?_⟩
  have mv : ∀ v, MeasurableSet (f ⁻¹' {v}) := fun v => (lf.isOpen_fiber v).measurableSet
  have ic : Integrable c μ := Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall hc1)
  have ae : ∀ᵐ z ∂μ, z ∈ S := mem_ae_iff.2 hμ
  simp only [map_sum, map_smul, smul_eq_mul]
  calc ∫ z, c z * Λ (σ.π (g * h z) a) ∂μ
      = ∫ z, ∑ v ∈ fin.toFinset, (f ⁻¹' {v}).indicator c z * Λ (σ.π g v) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae] with z hz
        rw [Finset.sum_eq_single (f z)]
        · rw [Set.indicator_of_mem (show z ∈ f ⁻¹' {f z} from rfl), map_mul]; rfl
        · intro v _ hv
          rw [Set.indicator_of_notMem (show z ∉ f ⁻¹' {v} from fun e => hv (Eq.symm e)), zero_mul]
        · exact fun e => absurd (fin.mem_toFinset.2 ⟨z, hz, rfl⟩) e
    _ = _ := by
        rw [integral_finset_sum _ fun v _ => (ic.indicator (mv v)).mul_const _]
        exact Finset.sum_congr rfl fun v _ => by rw [integral_mul_const, integral_indicator (mv v)]

end ArtinGaloisProofs.a5_avg
