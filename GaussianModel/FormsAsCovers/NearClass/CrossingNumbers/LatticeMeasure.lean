import GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.GenericFibre
import GaussianModel.FormsAsCovers.ShtukaGraph.Bands.UnitFlatBound
import GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Lattices
import GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.SublatticeCores

noncomputable section
namespace FormsAsCovers.Near.Cross
open Filter Topology Grand Grand.𝔸 Grand.Limit NumberField Tests Tests.Global FormsAsCovers.Tube
open FormsAsCovers.Graph (PairPlaces pair pole IsDivisor deg cl)
open scoped Matrix Matrix.Norms.Operator
variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N]

omit [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] in
theorem inTube_smul {c : Chain n} (z : c.z = 0) (t : c.InTube) (g : GL (Fin n) 𝔸) : (g • c).InTube := by
  obtain ⟨_, m, r⟩ := (c.inTube_iff (.sym 1)).1 t
  obtain ⟨s, A, rfl⟩ := c.exists_time m
  have A' := (c.carries_smul g).atomic.2 A
  refine ((g • c).inTube_iff (.sym 1)).2 ⟨_, A'.time_mem _, ((g • c).full_of_sharp _ (by simpa) A').2 (top_unique fun u _ => ?_)⟩
  have le : Chain.realSpan (c.fwd.stab s) ≤ (Chain.realSpan ((g • c).fwd.stab s)).comap (realMap g.1).1 :=
    Submodule.span_le.2 (Set.forall_mem_image.2 fun x m => Submodule.subset_span ⟨_, (c.carries_smul g).mem_stab m, real_mulVec ..⟩)
  have : realMap g.1 (real (g⁻¹.1 *ᵥ vec u 0)) ∈ Chain.realSpan ((g • c).fwd.stab s) := le (((c.full_of_sharp _ z A).1 r).ge trivial)
  rwa [← real_mulVec, Matrix.mulVec_mulVec, g.mul_inv, Matrix.one_mulVec] at this

open FormsAsCovers.Graph.GraphBandOrders in
theorem exists_linear {c : Chain n} (f : c.IsFixed) (z : c.z = 0) (zp : c.zp N = 0) (t : c.InTube) :
    ∃ h ∈ linearGL n, Stays (view c h) ∧ Accurate (view c h) N := by
  obtain ⟨g, s⟩ := Blur.Hodge.exists_stays (c := view c 1) (by simpa) (inTube_smul z t _)
  obtain ⟨σ, t, m⟩ : ∃ σ t, t ∈ FormsAsCovers.Graph.timesAt (view c 1) σ := ⟨_, _, smul_inv_smul (Chain.join g 1) (view c 1) ▸ mem_join g 1
    ((sub_add_cancel (start ((Chain.join g 1)⁻¹ • view c 1)) _).symm ▸ (timesAt_zero s).ge ⟨le_rfl, sub_pos.1 s.duration_pos⟩)⟩
  obtain ⟨g, -, e⟩ := exists_stays m
  obtain ⟨K, comm⟩ := exists_commute g fun a => exists_int (by
    rintro _ ⟨v, rfl⟩
    obtain rfl | o := eq_or_ne a 0
    · exact ⟨0, by simp [acting]⟩
    obtain ⟨b, i, k⟩ := acts_view f z (one_mem _) a o
    obtain ⟨x, p, q, r⟩ := e.ge ⟨v, rfl⟩
    rw [Chain.group_of_mem _ m.2.1] at p
    refine e.le ⟨_, Chain.group_of_mem _ m.2.1 ▸ k _ (Chain.atomic_radius _ m.2.1) x p, ?_, i.mem r⟩
    rw [real_mulVec, q, realMap_apply, Matrix.mulVec_mulVec, i]; rfl)
  let G := g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) K
  have s : Stays (view c (1 * reframe (Chain.join G 1))) := by
    rw [view_reframe]; exact stays_join m.1 m.2.1 (e.trans (spanOf_unit (Matrix.isUnits_det_units K)).symm)
  have lin : 1 * reframe (Chain.join G 1) ∈ linearGL n := mul_mem (one_mem _) <| reframe_mem fun a => by
    refine Matrix.ext fun i j => Prod.ext ?_ ?_
    · simpa only [Matrix.mul_apply (M := (Chain.join G 1).1), Matrix.mul_apply (N := (Chain.join G 1).1), Prod.fst_sum] using! congrFun₂ (comm a) i j
    · simp [Matrix.mul_apply, Prod.snd_sum, Chain.join, joinGL, Matrix.one_apply]
  obtain ⟨k, l, a⟩ := s.exists_accurate f lin (NeZero.ne N) (zp.trans_lt s.duration_pos)
  refine ⟨_ * reframe (Chain.join 1 k), mul_mem lin l, ?_⟩
  rw [view_reframe]; exact ⟨(s.change (g := 1) (γ := 1) (by simp) k).1, a⟩

theorem seen_std {n} (c : Chain n) : Flat.seen c Flat.std = c := by
  have : Flat.frame Flat.std = (1 : GL (Fin n) ℝ) := by rw [← columns_one]; exact frame_columns 1
  rw [seen_eq, this, Prod.mk_one_one, look, adelic.map_one, inv_one, one_smul]

variable {P : Type} [PairPlaces n P]

variable {S : Set P} {τ : P → ℝ → ℝ} (K : Charts S (fun p => (pair p).chain) τ N) {f g : Lattices n N → ℝ}

def mass (f : Lattices n N → ℝ) (l : ℕ) : ℝ := @volume P _ (fibreMeets P) S
  (weigh (K.patch (K.net.chart l)).label (K.atlas.weight (K.net.chart l) (K.net.part l * f)) (K.patch (K.net.chart l)).e) (K.patch (K.net.chart l)).e

variable (all : ∀ p, pole p = 0 → p ∈ S)
include all

end FormsAsCovers.Near.Cross
