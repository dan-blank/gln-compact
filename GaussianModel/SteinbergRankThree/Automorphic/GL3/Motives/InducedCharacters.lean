import GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.OpenSubgroup
import GaussianModel.Foundations.Statement.RiemannHypothesisMotives
import GaussianModel.Foundations.Motives.Conductors.GaloisCharacters

noncomputable section
namespace SteinbergRankThree.Full
open Filter Automorphic NumberField GaussianFoundations GaussianFoundations.Zeros.LFun GaussianFoundations.Motives.Conductors
open Complex (I exp)

variable {Y : Flow} {H : Subgroup Y}

theorem isChar_exp_pos (Y : Flow) (τ : ℝ) : IsChar 1 fun z : Y => exp (τ * Y.pos z * I) :=
  isChar_one_iff.2 ⟨by have := Y.continuous_pos; fun_prop, fun _ => by simp [Complex.norm_exp], fun _ _ => by
    simp [Y.pos_mul, mul_add, add_mul, Complex.exp_add]⟩

theorem isChar_induced (o : IsOpen (H : Set Y)) {d} {f : H → ℂ} (c : IsChar d f) : IsChar (H.index * d) (ind f) := by
  have := Curve.finite_cosets o
  refine Curve.char_induction (P := fun d f => IsChar (H.index * d) (ind f)) c ((isChar_const 0).of_eq rfl (by simp [ind]))
    (fun _ _ a b => (a.add b).of_eq (mul_add ..).symm fun z => ?_) fun ρ k u irr => ?_
  · exact (finsum_add_distrib (Set.toFinite _) (Set.toFinite _)).symm.trans (finsum_congr fun _ => by split <;> simp)
  obtain ⟨σ, τ, dim, e, -⟩ := Curve.exists_untwisted o ρ k u irr
  exact ((isChar_trace σ.hom σ.continuous fun z => Matrix.mem_unitaryGroup_iff.2 (by rw [← σ.unitary, ← map_mul, mul_inv_cancel, map_one])).mul
    (isChar_exp_pos Y τ)).of_eq ((mul_one _).trans (dim.trans (by simp))) fun z => (e z).symm

end SteinbergRankThree.Full
