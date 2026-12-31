import GaussianModel.FormsAsCovers.Boundary.Leaf.LogarithmicPole
import GaussianModel.FormsAsCovers.Boundary.Leaf.OpenFrames
import GaussianModel.FormsAsCovers.ShtukaGraph.Bands.ThetaProfileEquations

noncomputable section

namespace FormsAsCovers.Boundary.Leaf

open Real Set MeasureTheory NumberField Grand Grand.𝔸 FormsAsCovers.Infinity.Patch
open Matrix hiding vec exp_neg
open FormsAsCovers.Tube (view coords reframe)
open FormsAsCovers.Graph (thetaUnit IsGauss seedMap)
open FormsAsCovers.Graph.GraphBandOrders (acting quarter squareFrame exists_square)
open scoped SchwartzMap

variable {n k : ℕ}

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {i : 𝓞 (Fld n)} {c : Chain n} {K : Complexify n k}

section
variable (hi : i * i = -1)
include hi

theorem exists_acting (e : n = k + k) : ∃ K : Complexify n k, K.rot = acting n i := by
  obtain ⟨f, hf⟩ := exists_gaussian (acting n i).mulVecLin.toAddMonoidHom (by simp [acting, ← map_mul, smul_smul, hi, neg_mulVec]) e
  obtain ⟨K, rfl⟩ := exists_complexify f
  exact ⟨K, ext_of_mulVec_single fun a => (mulVec_single_one ..).trans (K.f.symm_apply_eq.2 (hf _).symm)⟩

theorem exists_root : ∃ u : (Fld n)ˣ, u.1 * u.1 = -1 ∧ (reframe.symm (multGL n u)).1 = (acting n i).map Int.cast :=
  have sq : (i : Fld n) * i = -1 := by simpa using congrArg (algebraMap _ (Fld n)) hi
  ⟨⟨i, -i, by simp [sq], by simp [sq]⟩, sq, Tube.isInt_mult rfl⟩

theorem isComplex_view (e : K.rot = acting n i) (fixed : c.IsFixed) (planar : c.IsPlanar) {h} (m : h ∈ linearGL n) : IsComplex K (view c h) :=
  have ⟨u, sq, int⟩ := exists_root hi
  isComplex_of_fixed fixed planar (i := u) (Units.ext (by simp; grind)) (by rw [Tube.conj_mult m, int, e])

theorem reframe_mem (two : fdeg n = 2) {g : GL (Fin n) 𝔸} (comm : Commute g.1 ((acting n i).map Int.cast)) : reframe g ∈ linearGL n := by
  obtain ⟨u, sq, int⟩ := exists_root hi
  replace comm := ((Commute.units_of_val (int ▸ comm)).map (reframe (n := n))).units_val
  rw [MulEquiv.apply_symm_apply, val_multGL] at comm
  have free : LinearIndependent ℚ ![1, u.1] := (LinearIndependent.pair_iff' one_ne_zero).2 fun a e => by
    rw [← e, Rat.smul_one_eq_cast] at sq
    linarith [mul_self_nonneg a, show a * a = -1 from mod_cast sq]
  refine mem_linearIn.2 fun a => Commute.eq ?_
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 ((free.span_eq_top_of_card_eq_finrank two.symm).ge (Submodule.mem_top (x := a)))
  rw [Fin.sum_univ_two, map_add, map_smul, map_smul, cons_val_zero, map_one]
  exact ((Commute.one_right _).smul_right _).add_right (comm.smul_right _)
end

variable [IsGauss (Fld n)] [Graph.RankOne n] [NeZero n] (two : n = 2)
include two

end FormsAsCovers.Boundary.Leaf
