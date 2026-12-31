import ArtinConjecture.GaloisFields.LFunctions.GodementJacquetLocal.LaurentPolynomialValue
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.LaurentPolynomialValue
variable {x : LF} {n : ℕ}

instance localFieldBorelSpace : BorelSpace x.K := ⟨rfl⟩
instance borelSpaceGroup : BorelSpace (x.G n) := ⟨rfl⟩

abbrev P (x : LF) (n : ℕ) : Type := Fin n → Fin n → x.K

abbrev mu (D : Ms x) (n : ℕ) : Measure (P x n) := Measure.pi fun _ => Measure.pi fun _ => D.dx

instance muHaar (D : Ms x) : (mu D n).IsAddHaarMeasure := by
  have := D.haar
  have : SigmaFinite D.dx := inferInstance
  have : (Measure.pi fun _ : Fin n => D.dx).IsAddHaarMeasure := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin n => D.dx) := inferInstance
  have : BorelSpace (Fin n → x.K) := inferInstance
  infer_instance

def tr (u l : P x n) : x.K := Matrix.trace (Matrix.of u * Matrix.of l)

theorem tr_eq (u l : P x n) : tr u l = ∑ i, ∑ j, u i j * l j i := by
  simp [tr, Matrix.trace, Matrix.mul_apply]

theorem tr_add (u l l' : P x n) : tr u (l + l') = tr u l + tr u l' := by
  simp [tr_eq, mul_add, Finset.sum_add_distrib]

theorem tr_sub (u v l : P x n) : tr (u - v) l = tr u l - tr v l := by
  simp [tr_eq, sub_mul, Finset.sum_sub_distrib]

theorem tr_cont (u : P x n) : Continuous (tr u) := by
  have : tr u = fun l => ∑ i, ∑ j, u i j * l j i := funext (tr_eq u)
  rw [this]; fun_prop

def box (x : LF) (n : ℕ) (R : ℝ) : Set (P x n) :=
  Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 R

theorem mem_box {R : ℝ} {l : P x n} : l ∈ box x n R ↔ ∀ i j, ‖l i j‖ ≤ R := by simp [box]

theorem box_compact (R : ℝ) : IsCompact (box x n R) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem box_open {R : ℝ} (hR : 0 < R) : IsOpen (box x n R) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_set_pi Set.finite_univ fun _ _ =>
    IsUltrametricDist.isOpen_closedBall _ hR.ne'

def ann (D : Ms x) (R : ℝ) : Set (P x n) := {w | ∀ l ∈ box x n R, D.ψ (tr w l) = 1}

theorem ann_open (D : Ms x) {R : ℝ} (hR : 0 < R) : IsOpen (ann (n := n) D R) := by
  obtain ⟨c, hc, -⟩ := SymplecticTransfer.exists_conductor (F := x.F) (v := x.v) D.ψ D.cont D.ne
  have q0 := zpow_pos (SymplecticTransfer.residueCard_pos₃ x.v) c
  refine isOpen_iff_mem_nhds.2 fun w hw => ?_
  have hb : (fun w' : P x n => w' - w) ⁻¹' box x n (SymplecticTransfer.qv x.v ^ c / R) ∈ 𝓝 w :=
    ((box_open (div_pos q0 hR)).preimage (continuous_id.sub continuous_const)).mem_nhds
      (mem_box.2 fun i j => by simp [(div_pos q0 hR).le])
  filter_upwards [hb] with w' hw' l hl
  have h1 : D.ψ (tr (w' - w) l) = 1 := hc _ (by
    rw [tr_eq]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg q0.le fun i _ =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg q0.le fun j _ => ?_
    rw [norm_mul]
    refine (mul_le_mul (mem_box.1 hw' i j) (mem_box.1 hl j i) (norm_nonneg _) (div_pos q0 hR).le).trans_eq ?_
    field_simp)
  have e : tr w' l = tr (w' - w) l + tr w l := by rw [tr_sub, sub_add_cancel]
  rw [e, AddChar.map_add_eq_mul, h1, hw l hl, one_mul]

variable {L : LL} {σ τ : Irr x n} {B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ} {μ : Measure (x.G n)} {Φ : x.W}

end ArtinGaloisProofs.LaurentPolynomialValue
