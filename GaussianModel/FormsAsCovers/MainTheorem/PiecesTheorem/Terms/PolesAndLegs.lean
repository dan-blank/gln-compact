import GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.ModelExistence
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.BigPolytope
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.CommonBase
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.OpenUnitPole
import GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Models

noncomputable section
namespace FormsAsCovers.Summit.Total
open Filter Topology Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period NumberField Diagonal.True
open GaussianFoundations (Lin World)
open FormsAsCovers.Cover.Model (Special)
open scoped Pointwise

variable {L : Lin} [World L] [Arith L] {n o d : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} {T : Total 𝓖 𝓗 S} (full : T.IsFull) {J P α : Type} [Countable J] [Divisors P] [Fintype α]

theorem val_half (j p) : T.val p (full.hom.exp (full.holds.half j)) = (T.place p).1.det.val (legs (Graph.base n) (Pi.single j 1)) := by
  obtain ⟨r, eq, e⟩ : ∃ r, r = -Pi.single j 1 ∧ parts 𝓖 𝓗 S (full.hom.exp (full.holds.half j)) = (0, 0, r, 0) := ⟨_, rfl, by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [parts, Core.IsFull.hom, Powers.expMap, Source.Holds.half, Core.IsFull.holds]⟩
  have k {n} [HasField n] (c : Chain n) (a) : c.val (anomalyExponent a) = c.fieldAnomaly a := by simp [anomalyExponent, Chain.fieldAnomaly]
  have leg (q : Pair n) : q.det.val (legs (Graph.base n) r) = q.chain.val (legs n r) := by
    simp only [legs, Fintype.linearCombination_apply, Fin.sum_univ_two, map_add, map_rat_smul, Matrix.cons_val, ← Chain.fieldMirror_val, k, ← Pair.first, ← Pair.second]; rfl
  rw [← neg_eq_iff_eq_neg.2 eq]
  have := leg (T.place p).1; simp [val, back, e, Over.val, Pair.val] at this ⊢; linarith

theorem half_eq (j p) : max (T.val p (full.hom.exp (full.holds.half j))) 0 =
    Real.log 2 * ![(T.place p).1.det.z, (T.place p).1.det.mirror.z] j + T.val p (full.hom.exp (full.holds.half j)) := by
  have seg (c : Chain (Graph.base n)) : max (-c.val (anomalyExponent (JointVariety.two _))) 0 = Real.log 2 * c.z := by
    rw [Chain.z, mul_div_cancel₀ _ (by positivity)]; simp [JointVariety.val_two, Chain.anomaly]
  have e := seg (T.place p).1.det.fieldMirror
  rw [Chain.fieldMirror_val, Chain.fieldMirror_z] at e
  rw [val_half]; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, legs, Fintype.linearCombination_apply_single, one_smul, Matrix.cons_val]
  exacts [by rw [← seg]; grind, by rw [← e]; grind]

theorem pull_exp (φ p) : (T.toBase full).pull ((T.toBase full).counted.val · φ) p = T.val p (full.hom.exp φ) :=
  (T.toBase full).cases p (fun q => by rw [Counted.Base.pull_val]; rfl) fun p z => by
    rw [Counted.Base.pull_zero z]; exact (DFunLike.congr_fun (Counted.Base.val_zero z) φ).symm

theorem pull_poles (v p) : (T.toBase full).pull (Prime.Yoneda.poles (Prime.Yoneda.marked (W := (T.toBase full).counted) full.holds) v) p =
    v.1 * max (T.val p (full.hom.exp (full.holds.half 0))) 0 + v.2 * max (T.val p (full.hom.exp (full.holds.half 1))) 0 := by
  refine (T.toBase full).cases p (fun q => by rw [Counted.Base.pull_val]; rfl) fun p z => ?_
  have this (ψ) : T.val p (full.hom.exp ψ) = 0 := DFunLike.congr_fun (Counted.Base.val_zero z) ψ
  rw [Counted.Base.pull_zero z, this, this]; simp

end FormsAsCovers.Summit.Total
