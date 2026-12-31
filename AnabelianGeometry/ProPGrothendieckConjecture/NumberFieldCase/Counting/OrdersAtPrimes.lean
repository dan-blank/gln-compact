import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.Counting.Part02
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂.H
open NumberField ProPGrothendieck.MeasureValuedCocycles Finset
open scoped Pointwise
variable {l : ℕ} [hl : Fact l.Prime] {K : Type} [Field K] [NumberField K]
open Classical in
def xo (l : ℕ) (T : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : T → ZMod l := (om (fun v => Multiplicative.ofAdd fun q : T => if v = q then (1 : ZMod l) else 0) I).toAdd
def xf (T : Finset (Ideal (𝓞 K))) (d : Ideal (𝓞 K) → Multiplicative (ZMod l)) : (T → ZMod l) →+ ZMod l := .mk' (fun v => ∑ q, v q * (d q).toAdd) fun _ _ => by simp [add_mul, sum_add_distrib]
theorem xf_xo_eq_om {T : Finset (Ideal (𝓞 K))} {d : Ideal (𝓞 K) → Multiplicative (ZMod l)} {I : Ideal (𝓞 K)} (h : ∀ v, v.IsMaximal → I ≤ v → v ∈ T ∨ d v = 1) : xf T d (xo l T I) = (om d I).toAdd := by
  classical
  refine congrArg Multiplicative.toAdd ((idealExtension_map (xf T d).toMultiplicative _ I).symm.trans (om_congr_of_isMaximal fun v m o => ?_))
  show Multiplicative.ofAdd (∑ q : T, (if v = q then 1 else 0) * (d q).toAdd) = d v
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_coe_sort T fun q => if v = q then (d q).toAdd else 0, sum_ite_eq]
  split_ifs with n
  · rfl
  · exact ((h v m o).resolve_left n).symm
variable {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] {ζ : 𝓞 K} (z : IsPrimitiveRoot ζ l)
include z
omit z
end ProPGrothendieck.NumberFieldCase₂.H
