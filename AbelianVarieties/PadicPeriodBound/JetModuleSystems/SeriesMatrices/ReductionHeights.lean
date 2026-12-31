import AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.SeriesReduction
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.OperatorAlgebra
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.FoundationStatement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PeriodBoundJetGap (Fld)

theorem deg_map {O L V : Type} [CommRing O] [CommRing L] (f : O →+* L) (p : MvPolynomial V O) (v) : (MvPolynomial.map f p).degreeOf v ≤ p.degreeOf v := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup]; exact Finset.sup_mono (support_map_subset f p)
theorem mulCoeffMatrix_map {O L V ι κ : Type} [CommRing O] [CommRing L] [Fintype V] [DecidableEq V] (f : O →+* L) {e e' : V → ℕ} (t : Matrix κ ι (MvPolynomial V O)) :
    truncatedMulMatrix e' e (t.map (MvPolynomial.map f)) = (truncatedMulMatrix e' e t).map f := by
  ext y x; simp only [truncatedMulMatrix, map_apply, ← coeff_map, map_mul, map_monomial, map_one]
variable {b : Base} {V : Type} [Fintype V] {A : Arith} {F : Fld} (W : GlobalLocalConeSystem A b F) {ι κ μ ν : ExponentialSizeIndexSets b} {a a' : MonomialBoxLevel b V} {v : Win F} {H : ℕ → ℝ}
abbrev kv (v : Win F) (j : ℕ) := (v j).k
abbrev OO (F : Fld) (j : ℕ) := 𝓞 (F.L j)
def IsReductionModPrime (v : Win F) (φ : LaurentMatrixFamily V F.L κ ι) (φ' : LaurentMatrixFamily V (kv v) κ ι) : Prop :=
  ∀ᶠ j in (b.U : Filter ℕ), ∀ i' i, (φ j i' i, φ' j i' i) ∈ SeriesReductionSubring V (v j).ρ (RingOfIntegers.coe_injective (K := F.L j))
variable {φ : LaurentMatrixFamily V F.L κ ι} {φ' : LaurentMatrixFamily V (kv v) κ ι}
theorem IsReductionModPrime.mul {χ : LaurentMatrixFamily V F.L μ κ} {χ'} (h' : IsReductionModPrime v χ χ') (h : IsReductionModPrime v φ φ') : IsReductionModPrime v (fun j => χ j * φ j) fun j => χ' j * φ' j :=
  (h'.and h).mono fun _ c _ _ => sum_mem_seriesReduction _ fun _ _ => mul_mem_seriesReduction (c.1 _ _) (c.2 _ _)
theorem red_ite {P : ∀ j, κ.ι j → ι.ι j → Prop} {_ : ∀ j y x, Decidable (P j y x)} (q : IsQuasiIsomorphism₂ (k := kv v) fun j y x => if P j y x then 1 else 0) (x) :
    W.red v (W.S.op (fun j y x => if P j y x then 1 else 0) x) = (W.Z v).op (fun j y x => if P j y x then 1 else 0) (W.red v x) := by
  have e : ∀ {k : ℕ → Type} [∀ j, Field (k j)] (f : ∀ j, OO F j →+* k j), (fun j => Matrix.map (fun y x => if P j y x then 1 else 0) (f j) : Mat k κ ι) =
      fun j y x => if P j y x then 1 else 0 := fun f => by
    funext j y x; exact (apply_ite (f j) _ _ _).trans (by simp)
  have := W.red_int v ι κ (fun j y x => if P j y x then 1 else 0) ((e fun j => (v j).ρ).symm.subst q) x
  rwa [e fun j => (v j).ρ, e fun j => algebraMap _ (F.L j)] at this
section
variable {f : ∀ j, ι.ι j × ν.ι j → κ.ι j} (i : ∀ᶠ j in (b.U : Filter ℕ), (f j).Injective) (s : (ι.mul ν).Sim κ) (ρ : RenamingFamily ν)
include i s
theorem red_cop (x) : W.red v (cop W.S ν f ρ x) = cop (W.Z v) ν f ρ (W.red v x) :=
  (red_ite W (ι := ι.mul ν) (IsQuasiIsomorphism₂.mx i s) _).trans (congrArg _ (W.red_cp _ _ _ _ _))
end
theorem quasiIso_for_most_places {θ : Mat (OO F) κ ι} {C : ℝ} (h : Bud b H) (q : IsQuasiIsomorphism₂ (k := F.L) fun j => PeriodBoundConeSystems.up (θ j)) (s : ∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C * H j) (θ j)) :
    ∀ᶠ v in Most b F H, IsQuasiIsomorphism₂ (k := kv v) fun j => (θ j).map (v j).ρ := by
  obtain ⟨c, l⟩ := ι.small
  refine (most_rank θ H _ ι.pos (|C| + |c|) ((s.and l).mono fun j ⟨s, l⟩ => ?_)).mono fun v m =>
    IsQuasiIsomorphism₂.iff.2 ⟨q.sim, ((IsQuasiIsomorphism₂.iff.1 q).2.add m).congr fun _ => by ring⟩
  obtain ⟨p, p'⟩ := GK.H_le h j
  refine ⟨0, fun _ => |C| * H j, fun _ => le_rfl, fun _ => by positivity, fun x y σ => (s x y σ).trans (Real.exp_le_exp.2 (by
    simpa using mul_le_mul_of_nonneg_right (le_abs_self C) p')), ?_⟩
  have := mul_le_mul_of_nonneg_left (l.trans (mul_le_mul (le_abs_self c) p (zero_le_one.trans (b.ge j)) (abs_nonneg c))) (ι.pos j).le
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.zero_apply, mul_zero]; linarith
def HasCoeffHouseBound {L σ : Type} [Field L] (h : ℝ) (p : MvPolynomial σ (𝓞 L)) : Prop := ∀ m (τ : L →+* ℂ), ‖τ (p.coeff m)‖ ≤ Real.exp h
theorem height_mulCoeffMatrix {L σ ι κ : Type} [Field L] [Fintype σ] [DecidableEq σ] {h} {t : Matrix κ ι (MvPolynomial σ (𝓞 L))} (p : ∀ i' i, HasCoeffHouseBound h (t i' i)) {e e'} :
    HasEntriesOfHouseLe h (truncatedMulMatrix e' e t) := fun y x τ => by
  rw [truncatedMulMatrix, coeff_mul_monomial']; split_ifs; exacts [by simpa using p _ _ _ τ, by simpa using Real.exp_nonneg _]
structure Low (a : MonomialBoxLevel b V) (H : ℕ → ℝ) (φ : LaurentMatrixFamily V F.L κ ι) (D : ∀ j, MvPolynomial (Option V) (OO F j)) (t : PM (OO F) (Option V) κ ι) : Prop where
  ne : ∀ᶠ j in (b.U : Filter ℕ), D j ≠ 0
  deg : ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), (∀ v, ((D j).degreeOf v : ℝ) ≤ ε * a.s j v) ∧
    ∀ i' i v, ((t j i' i).degreeOf (some v) : ℝ) ≤ ε * a.s j (some v)
  ht : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), HasCoeffHouseBound (C * H j) (D j) ∧ ∀ i' i, HasCoeffHouseBound (C * H j) (t j i' i)
  eq : Nul (k := F.L) a fun j => pl V _ (MvPolynomial.map (algebraMap _ (F.L j)) (D j)) • φ j - ((t j).map (MvPolynomial.map (algebraMap _ (F.L j)))).map (pl V _)

end JetModuleSystems.S
