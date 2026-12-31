import AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.EvaluationMatrix
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Laws
import AbcConjecture.Foundations.Preliminaries.Filtrations.JointLaws
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.MapsInto
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.PiecesLaws

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section
variable {k V ι κ ν N : Type} [Field k] [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] {s : V → ℕ}
theorem rank_edge₁ {μ J : Type} [Fintype μ] [Fintype J] (f : J → V) {ε : ℝ} (e : 0 ≤ ε) (p : ∀ v, 0 < s v) {A : Matrix μ (ι × ExponentBox₅ s) k}
    (h : ∀ y x, (∀ v, x.2 (f v) + ⌊ε * s (f v)⌋₊ < s (f v)) → A y x = 0) : (A.rank : ℝ) ≤ card J * (ε * card (ι × ExponentBox₅ s)) := by
  refine le_trans ?_ (cod_edge (k := k) f (d := fun v => ⌊ε * s (f v)⌋₊) p fun v => Nat.floor_le (by positivity))
  refine (rank_le_cod (U' := ⊥) fun x hx => _root_.funext fun y => Finset.sum_eq_zero fun a _ => ?_).trans_eq (add_eq_left.2 (by simp))
  exact mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => h y a fun v => not_le.1 fun l => n (mem_zeroCoordinates_iff.1 ((Submodule.mem_iInf _).1 hx v) a l))
theorem evalMatrix_mul_mulCoeffMatrix (ψ : JetModuleSystems.PolynomialModuleStructure V k ν) (w) (t : Matrix κ ι (MvPolynomial V k)) (y x) (h : ∀ v, (t y.1 x.1).degreeOf v + x.2 v < s v ∨ ψ (X v ^ s v) = 0) :
    (oneKronecker κ (monomialEvaluationMatrix s ψ w) * truncatedMulMatrix s s t) y x = (atM ψ t * oneKronecker ι (monomialEvaluationMatrix s ψ w)) y x := by
  have := box_sum (e := s) ψ.toLinearMap (t y.1 x.1 * monomial (mon x.2) 1) fun m hm => or_iff_not_imp_right.2 fun n v => by
    refine not_le.1 fun l => (h v).elim (fun d => ?_) fun z => n ?_
    · have := monomial_le_degreeOf v (mem_support_iff.2 (le_of_coeff hm).2)
      have e : mon x.2 v = x.2 v := rfl
      rw [Finsupp.tsub_apply] at this; omega
    · rw [← add_tsub_cancel_of_le (Finsupp.single_le_iff.2 l), ← one_mul (1 : k), ← monomial_mul_monomial, ← X_pow_eq_monomial]
      simp [z]
  replace := congrArg (fun A => (A *ᵥ w) y.2) this
  simp only [AlgHom.toLinearMap_apply, map_mul, ← mulVec_mulVec, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simpa [mul_apply, Fintype.sum_prod_type, one_apply, atM, truncatedMulMatrix, monomialEvaluationMatrix, mul_comm, mulVec.eq_1 (ψ (t _ _)), dotProduct] using this
end
variable {b : Base} {ι κ μ ν : ExponentialSizeIndexSets b}
section
variable {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] (S : UltrafilterModuleSystem b R G)
theorem _root_.JetModuleSystems.UltrafilterModuleSystem.gr_fix (Γ : ∀ j, Subgroup (G j)) {d} {ρ : Rg G ι} {x} (f : IsConstantOnFibres d ρ) (h : S.gr d 1 x = x) (r : ∀ g : ∀ j, Γ j, S.ren (fun j => g j) x = x)
    (m : ∀ᶠ j in (b.U : Filter ℕ), ∀ a, ρ j a ∈ Γ j) : S.gr d ρ x = x := by
  have := UltrafilterModuleSystem.into_iff.1 ((mapsIntoStatement_holds _ _ _ S).stab (fun j => (Γ j).prod ⊥) x fun γ => by
    rw [show (fun j => (γ j).1.2.1) = fun _ => 1 from _root_.funext fun j => congrArg _ (Subgroup.mem_bot.1 (γ j).2.2), (S.laws S.asymptoticCondition_blockDiagonal_iff).op_one]
    exact r fun j => ⟨_, (γ j).2.1⟩)
  refine Fil.eq_of_le_of_mean (fun c => ?_) (mean_map_filtration _ _).ge
  obtain ⟨s, s', p, q, u⟩ := (this c).eq
  rw [S.gr_step d ρ x p, ← h, S.gr_step d 1 x q]
  refine S.cls_le ((u.and m).mono fun j u => ?_)
  rw [S.e_gr _ _ _ (f j), S.embed_graded_one_eq_gradedTranslateSubmodule]
  exact iSup_mono fun a => (translate_gradedPiece _).trans_le ((gradedPiece_mono₂ ((PP.Sub.map_one _).ge.trans
    (u.1 (_, 1) ⟨(ρ j a, 1), ⟨u.2 a, Subgroup.mem_bot.2 rfl⟩, rfl⟩))).trans ((S.a j).one _ _).ge)
variable {S} {V : Type} [Fintype V] [DecidableEq V] (v : S.ValLaws V) {e e' : BoxSides b V} {u : S.X (ι.mul e.ix)} (h : S.Mod e u)
include v h
theorem graded_value_split (ψ : PolynomialModuleFamily R V ν) (d : ∀ j, ν.ι j → ℕ) (z : ∀ᶠ j in (b.U : Filter ℕ), ∀ p y x, ψ j p y x ≠ 0 → d j y = d j x) :
    S.gr (ι := ι.mul ν) (fun j a => d j a.2) 1 (S.vl e ψ u) = S.vl e ψ u :=
  ((mapsIntoStatement_holds _ _ _ S).split _ _).2 ((v.hom e ψ ψ u h).sp (z.mono fun j z _ ⟨a, c, k⟩ => Submodule.subset_span ⟨a, diagonal (c ∘ d j), fun p => by
    ext y x
    by_cases n : ψ j p y x = 0
    · simp [n]
    · simp [z p y x n, mul_comm], by rw [← k, ← diagonal_one, diagonal_kronecker_diagonal]; simp⟩))
end
variable {V : Type} [Fintype V] {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {a a' a'' : MonomialBoxLevel b V}
  {φ : LaurentMatrixFamily V k κ ι} {t t' : PM k (Option V) κ ι} {D : ∀ j, MvPolynomial (Option V) (k j)}
abbrev kn (ι : ExponentialSizeIndexSets b) (c : Mat k ν μ) : Mat k (ι.mul ν) (ι.mul μ) := fun j => (1 : Matrix (ι.ι j) (ι.ι j) (k j)) ⊗ₖ c j
theorem littleO_of_eventually_le {f : ℕ → ℝ} (C : ℕ) (h : ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), 0 ≤ f j ∧ f j ≤ C * (ε * card (ι.ι j))) : ι.Lil f :=
  ExponentialSizeIndexSets.Lil.iff.2 fun ε e => (h (ε / (C + 1)) (by positivity)).mono fun j h => (abs_of_nonneg h.1).trans_le (h.2.trans (by
    rw [← mul_assoc]; gcongr; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith))
variable {rp : ∀ j, PeriodBoundConeSystems.FieldMatrixRepresentation (F j) (k j)} {L : StableSubobjectLattices W rp b} (hL : L.Laws) {m : LevelwiseModuleStructure L} (v : m.ms.ValLaws (Option V)) {u : L.X (amb ι a)}
include v
variable (h : m.ms.Mod a.sd u)
include h
end JetModuleSystems.S
