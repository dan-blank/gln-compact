import Reciprocity.FontaineMazur.Ground.Pairing.Basic
import Reciprocity.FontaineMazur.Ground.Lattice.Gluing

noncomputable section

open MetricLattice RealFiltration

namespace FontaineMazurTheory

open Bundle.Lat

variable {Λ : DepthSpace} {E : Bundle Λ} {ι : Type*} {s : Finset ι} {δ : ι → Λ} {x x' : ι → RealFiltration E.Sub}
  {R R' : ℝ} {i : ι} {Y : E.Lat}

def dataLat (s : Finset ι) (δ : ι → Λ) (x : ι → RealFiltration E.Sub) : E.Lat :=
  glue s fun i => filtLat (δ i) (x i)

theorem supportedOn_filtLat {δ : Λ} {x : RealFiltration E.Sub} (hδ : 0 ≤ δ) (hx : x.IsBounded R) :
    (filtLat δ x).SupportedOn δ := ⟨hδ, _, boundedBy_filtLat hδ (hx.mono (le_abs_self R)) (abs_nonneg R)⟩

@[simp] theorem dataLat_empty : dataLat ∅ δ x = E.o := glue_empty _

@[simp] theorem dataLat_singleton : dataLat {i} δ x = filtLat (δ i) (x i) := glue_singleton ..

variable (apart : Depth.Apart s δ)
include apart

variable (hx : ∀ i ∈ s, (x i).IsBounded R)
include hx

theorem supportedOn_data : ∀ i ∈ s, (filtLat (δ i) (x i)).SupportedOn (δ i) :=
  fun i hi => supportedOn_filtLat (apart.nonneg i hi) (hx i hi)

theorem boundedBy_dataLat (hR : 0 ≤ R) : (dataLat s δ x).BoundedBy (R • ∑ i ∈ s, δ i) := by
  rw [Finset.smul_sum]
  exact boundedBy_glue (apart.smul fun _ _ => hR) fun i hi => boundedBy_filtLat (apart.nonneg i hi) (hx i hi) hR

theorem val_dataLat : val (dataLat s δ x) = ∑ i ∈ s, size (δ i) * (x i).mean :=
  (val_glue apart (supportedOn_data apart hx)).trans
    (Finset.sum_congr rfl fun i hi => val_filtLat (apart.nonneg i hi) (hx i hi))

theorem vol_dataLat (S : E.Sub) : (dataLat s δ x).vol S = ∑ i ∈ s, (filtLat (δ i) (x i)).vol S :=
  vol_glue apart (supportedOn_data apart hx) S

theorem lovasz_vol_dataLat (y : RealFiltration E.Sub) :
    y.lovasz (dataLat s δ x).vol = ∑ i ∈ s, pairing (δ i) y (x i) := by
  rw [Finset.sum_congr rfl fun i hi => pairing_eq_lovasz_vol (apart.nonneg i hi) (hx i hi) y]
  simp only [lovasz]
  rw [← MeasureTheory.integral_finset_sum _ fun i _ =>
    y.integrable_layerCakeIntegrand (filtLat (δ i) (x i)).exists_lipschitzWith_vol.choose_spec]
  simp only [layerCakeIntegrand, vol_dataLat apart hx, Finset.sum_sub_distrib]

theorem le_dataLat_iff (nonpos : ∀ i ∈ s, x i ≤ 0) :
    Y ≤ dataLat s δ x ↔ Y ≤ E.o ∧ ∀ i ∈ s, Y ≤ filtLat (δ i) (x i) := by
  exact le_glue_iff apart (supportedOn_data apart hx) fun i hi =>
    (filtLat_mono (apart.nonneg i hi) (hx i hi) (isInterleaved_self 0 le_rfl) (nonpos i hi)).trans
      (filtLat_zero (apart.nonneg i hi)).le

variable (hx' : ∀ i ∈ s, (x' i).IsBounded R')
include hx'

theorem dataLat_mono (le : ∀ i ∈ s, x i ≤ x' i) : dataLat s δ x ≤ dataLat s δ x' :=
  glue_mono apart (supportedOn_data apart hx) (supportedOn_data apart hx') fun i hi =>
    filtLat_mono (apart.nonneg i hi) (hx i hi) (hx' i hi) (le i hi)

end FontaineMazurTheory
