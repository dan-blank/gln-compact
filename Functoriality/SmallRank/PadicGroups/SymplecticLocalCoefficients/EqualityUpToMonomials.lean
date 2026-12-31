import Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.SimpleReflection
import Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.OneDimensionalAlgebra
import Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.OpenCellIntegrals
import Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.GenericTransfer
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic LocalHarmonicAnalysis.MirabolicRankinSelberg SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {f g f' g' h : ℂ → ℂ} {χ : Fv F v → ℂ}
variable (v) in
def EqUpToMonomial (f g : ℂ → ℂ) : Prop := ∃ (c : ℂ) (k : ℤ), c ≠ 0 ∧ ∀ᶠ s in lR, f s = c * Xs v s ^ k * g s
theorem EqUpToMonomial.of (e : ∀ᶠ s in lR, f s = g s) : EqUpToMonomial v f g := ⟨1, 0, one_ne_zero, e.mono fun s e => by simp [e]⟩
theorem EqUpToMonomial.refl : EqUpToMonomial v f f := .of (.of_forall fun _ => rfl)
theorem EqUpToMonomial.mul (a : EqUpToMonomial v f g) (b : EqUpToMonomial v f' g') : EqUpToMonomial v (fun s => f s * f' s) fun s => g s * g' s :=
  let ⟨c, k, c0, a⟩ := a; let ⟨c', k', c0', b⟩ := b
  ⟨c * c', k + k', mul_ne_zero c0 c0', (a.and b).mono fun s e => by simp only [e.1, e.2, zpow_add₀ (residueCardNegPow_ne_zero s)]; ring⟩
theorem EqUpToMonomial.inv (a : EqUpToMonomial v f g) : EqUpToMonomial v (fun s => (f s)⁻¹) fun s => (g s)⁻¹ :=
  let ⟨c, k, c0, a⟩ := a
  ⟨c⁻¹, -k, inv_ne_zero c0, a.mono fun s e => by simp only [e, _root_.zpow_neg, _root_.mul_inv]⟩
theorem EqUpToMonomial.symm (a : EqUpToMonomial v f g) : EqUpToMonomial v g f :=
  let ⟨c, k, c0, a⟩ := a
  ⟨c⁻¹, -k, inv_ne_zero c0, a.mono fun s e => by
    have := zpow_ne_zero k (residueCardNegPow_ne_zero (v := v) s)
    simp only [e, _root_.zpow_neg]; field_simp⟩
theorem EqUpToMonomial.trans (a : EqUpToMonomial v f g) (b : EqUpToMonomial v g h) : EqUpToMonomial v f h :=
  let ⟨c, k, c0, a⟩ := a; let ⟨c', k', c0', b⟩ := b
  ⟨c * c', k + k', mul_ne_zero c0 c0', (a.and b).mono fun s e => by simp only [e.1, e.2, zpow_add₀ (residueCardNegPow_ne_zero s)]; ring⟩
theorem EqUpToMonomial.prod {I : Type} (S : Finset I) {f g : I → ℂ → ℂ} (a : ∀ i, EqUpToMonomial v (f i) (g i)) :
    EqUpToMonomial v (fun s => ∏ i ∈ S, f i s) fun s => ∏ i ∈ S, g i s := by
  induction S using Finset.induction_on with
  | empty => exact .refl
  | insert i S h ih => simp only [Finset.prod_insert h]; exact (a i).mul ih
theorem EqUpToMonomial.ne (a : EqUpToMonomial v f g) (b : ∀ᶠ s in lR, g s ≠ 0) : ∀ᶠ s in lR, f s ≠ 0 :=
  let ⟨c, k, c0, a⟩ := a
  (a.and b).mono fun s e => by simp [e.1, e.2, c0, zpow_ne_zero k (residueCardNegPow_ne_zero s)]
theorem EqUpToMonomial.const {c : ℂ} (h : c ≠ 0) : EqUpToMonomial v (fun _ => c) fun _ => 1 := ⟨c, 0, h, .of_forall fun s => by simp⟩
theorem EqUpToMonomial.tw (q : IsQuasiCharacter₃ χ) {a} (h : a ≠ 0) : EqUpToMonomial v (fun s => tw χ s a) fun _ => 1 :=
  let ⟨m, hm⟩ := exists_norm_zpow h
  ⟨χ a, -m, q.ne h, .of_forall fun s => by simp only [SymplecticLocalCoefficients₂.tw, hm, cpow_q, mul_one]⟩
theorem eqUpToMonomial_iff : EqUpToMonomial v f g ↔ ∃ (c : ℂ) (k : ℤ) (x₀ : ℝ), c ≠ 0 ∧ ∀ s : ℂ, x₀ < s.re → f s = c * (qv v : ℂ) ^ (k * s) * g s := by
  have e : ∀ (k : ℤ) (s : ℂ), (qv v : ℂ) ^ (k * s) = Xs v s ^ (-k) := fun k s => by
    rw [Xs, ← Complex.cpow_int_mul]; congr 1; push_cast; ring
  refine ⟨fun ⟨c, k, c0, a⟩ => let ⟨x, a⟩ := ev_lR.1 a; ⟨c, -k, x, c0, fun s hs => by rw [e, neg_neg]; exact a s hs⟩,
    fun ⟨c, k, x, c0, a⟩ => ⟨c, -k, c0, ev_lR.2 ⟨x, fun s hs => by rw [← e]; exact a s hs⟩⟩⟩
theorem EqUpToMonomial.mono {ε : ℂ → ℂ} (h : LocalHarmonicAnalysis.Ja.Mono v ε) : EqUpToMonomial v (fun s => ε (1 - s)) fun _ => 1 :=
  let ⟨c, f, c0, h⟩ := h
  eqUpToMonomial_iff.2 ⟨c * (qv v : ℂ) ^ (-f : ℂ), f, 0, mul_ne_zero c0 (Complex.cpow_ne_zero_iff.2 (.inl qc0)), fun s _ => by
    rw [h, mul_one, mul_assoc, ← Complex.cpow_add _ _ qc0]; congr 2; ring⟩
variable {η η' : (Fv F v)ˣ →* ℂˣ}
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymmetricPowerDeduction SymmetricPowerDeduction.Loc LocalCoefficients.SymplecticLocalCoefficients₂ LocalHarmonicAnalysis.MirabolicRankinSelberg WeilDeligneTheory
open SymplecticTransfer hiding dualP
open AutomorphicComparison (Rp GLv)
attribute [local instance] PrincipalSeriesSegments.fact_weilGroupTheorems
variable {x : Pt} {n : ℕ} {t : Fin n → ℂˣ}
theorem L_unr {φ : Par x} (h : Unr φ) (s : ℂ) : ParameterLFactorInv φ s = ((sat φ).map fun a => 1 - a * (qv x.v : ℂ) ^ (-s)).prod := by
  rw [ParameterLFactorInv, sat, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  have := h a ha
  simp only [locOf, Function.comp] at this ⊢
  rw [if_pos this.2, this.1, Lc.q_eq, mul_assoc, Complex.ofReal_natCast, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (by have := GaloisRepresentationBasics.q_pos x; exact_mod_cast this.ne'))]
  congr 3; simp
end LocalCoefficients.SymplecticLocalCoefficients
end
end
