import Mathlib
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace HeckeSumCosetOrbit
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (v : Pl K)

def AdelicComponentAt (n : ℕ) : G K n →* GL (Fin n) (v.adicCompletion K) := GeneralLinearGroup.map (UnitaryCuspidalRepresentation.adeleProjFinitePlace v)

def sv (y : v.adicCompletion K) : Ad K :=
  (0, RestrictedProduct.single (fun w : Pl K => w.adicCompletionIntegers K) v y)

theorem finiteInclusion_val_apply (x : GL (Fin n) (v.adicCompletion K)) (a b : Fin n) : (finitePlaceEmbedding v x).val a b =
    (1 : Matrix (Fin n) (Fin n) (Ad K)) a b +
      sv v (x.val a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K)) a b) := rfl

theorem adeleProjFinitePlace_single_same (y : v.adicCompletion K) : UnitaryCuspidalRepresentation.adeleProjFinitePlace v (sv v y) = y :=
  RestrictedProduct.single_eq_same (fun w : Pl K => w.adicCompletionIntegers K) v y

theorem adeleProjFinitePlace_single_of_ne {w : Pl K} (h : w ≠ v) (y : v.adicCompletion K) : UnitaryCuspidalRepresentation.adeleProjFinitePlace w (sv v y) = 0 :=
  RestrictedProduct.single_eq_of_ne' (fun w : Pl K => w.adicCompletionIntegers K) _ h.symm

theorem P_j (x : GL (Fin n) (v.adicCompletion K)) : AdelicComponentAt v n (finitePlaceEmbedding v x) = x := Units.ext (by
  refine Matrix.ext fun a b => ?_
  show UnitaryCuspidalRepresentation.adeleProjFinitePlace v ((finitePlaceEmbedding v x).val a b) = x.val a b
  rw [finiteInclusion_val_apply, map_add, UnipotentRadicalParametrization.one_ent, adeleProjFinitePlace_single_same]
  abel)

theorem adeleProjFinitePlace_finitePlaceEmbedding_same (x : GL (Fin n) (v.adicCompletion K)) (a b : Fin n) :
    UnitaryCuspidalRepresentation.adeleProjFinitePlace v ((finitePlaceEmbedding v x).val a b) = x.val a b :=
  congrArg (fun m : GL (Fin n) (v.adicCompletion K) => m.val a b) (P_j v x)

theorem adeleProjInfinitePlace_finitePlaceEmbedding (w : InfinitePlace K) (x : GL (Fin n) (v.adicCompletion K)) (a b : Fin n) :
    UnitaryCuspidalRepresentation.adeleProjInfinitePlace w ((finitePlaceEmbedding v x).val a b) = (1 : Matrix (Fin n) (Fin n) w.Completion) a b := by
  rw [finiteInclusion_val_apply, map_add, UnipotentRadicalParametrization.one_ent]
  exact add_zero _

theorem adeleProjFinitePlace_finitePlaceEmbedding_eq_one {w : Pl K} (h : w ≠ v) (x : GL (Fin n) (v.adicCompletion K)) (a b : Fin n) :
    UnitaryCuspidalRepresentation.adeleProjFinitePlace w ((finitePlaceEmbedding v x).val a b) = (1 : Matrix (Fin n) (Fin n) (w.adicCompletion K)) a b := by
  rw [finiteInclusion_val_apply, map_add, UnipotentRadicalParametrization.one_ent, adeleProjFinitePlace_single_of_ne v h, add_zero]

theorem ad_ext' {a b : Ad K} (h1 : ∀ w, UnitaryCuspidalRepresentation.adeleProjInfinitePlace w a = UnitaryCuspidalRepresentation.adeleProjInfinitePlace w b)
    (h2 : ∀ w, UnitaryCuspidalRepresentation.adeleProjFinitePlace w a = UnitaryCuspidalRepresentation.adeleProjFinitePlace w b) : a = b :=
  Prod.ext (funext h1) (RestrictedProduct.ext _ _ h2)

theorem mem_integralGeneralLinearAt_iff {x : GL (Fin n) (v.adicCompletion K)} : x ∈ KO v n ↔
    ∀ a b, x.val a b ∈ v.adicCompletionIntegers K ∧ (x⁻¹).val a b ∈ v.adicCompletionIntegers K := by
  constructor
  · rintro ⟨y, rfl⟩ a b
    refine ⟨(y.val a b).2, ?_⟩
    rw [← map_inv]
    exact ((y⁻¹).val a b).2
  · intro h
    let f := (v.adicCompletionIntegers K).subtype
    let M : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) := fun a b => ⟨x.val a b, (h a b).1⟩
    let M' : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) := fun a b => ⟨(x⁻¹).val a b, (h a b).2⟩
    have hM : M.map f = x.val := by ext a b; rfl
    have hM' : M'.map f = (x⁻¹).val := by ext a b; rfl
    have hinj : Function.Injective (fun m : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) => m.map f) :=
      Matrix.map_injective Subtype.val_injective
    have i1 : M * M' = 1 := hinj (by
      show (M * M').map f = (1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K)).map f
      rw [Matrix.map_mul, hM, hM', Matrix.map_one f (map_zero f) (map_one f)]
      exact x.mul_inv)
    have i2 : M' * M = 1 := hinj (by
      show (M' * M).map f = (1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K)).map f
      rw [Matrix.map_mul, hM, hM', Matrix.map_one f (map_zero f) (map_one f)]
      exact x.inv_mul)
    exact ⟨⟨M, M', i1, i2⟩, Units.ext hM⟩

theorem blockScalarDiagonal_mem_integralGeneralLinearAt (j : ℕ) (u : (v.adicCompletion K)ˣ) (hu : Valued.v u.val = 1) :
    (blockScalarDiagonal j u : GL (Fin n) (v.adicCompletion K)) ∈ KO v n := by
  refine (mem_integralGeneralLinearAt_iff v).2 fun a b => ?_
  have h1 : u.val ∈ v.adicCompletionIntegers K :=
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hu.le
  have h2 : (u⁻¹).val ∈ v.adicCompletionIntegers K :=
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one])
  constructor
  · show diagonal (fun c : Fin n => if c.val < j then u.val else 1) a b ∈ _
    by_cases e : a = b
    · subst e
      rw [diagonal_apply_eq]
      split_ifs
      · exact h1
      · exact one_mem _
    · rw [diagonal_apply_ne _ e]
      exact zero_mem _
  · show diagonal (fun c : Fin n => if c.val < j then (u⁻¹).val else 1) a b ∈ _
    by_cases e : a = b
    · subst e
      rw [diagonal_apply_eq]
      split_ifs
      · exact h2
      · exact one_mem _
    · rw [diagonal_apply_ne _ e]
      exact zero_mem _

end HeckeSumCosetOrbit
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace HeckeSumCosetOrbit
open UnipotentRadicalParametrization
variable {K : Type} [Field K] [NumberField K] {n i : ℕ}

instance : BorelSpace (UnitaryCuspidalRepresentation.AdelicGL₃ n K) := ⟨rfl⟩

variable {μ : Measure (Blk n i → Ad K)} [μ.IsAddHaarMeasure] {D : Set (Blk n i → Ad K)}

theorem norm_le_one {φ : G K n → ℂ} (hne : φ ≠ 0) {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) {z : G K n} {c : ℂ}
    (h : ∀ g, φ (z * g) = c * φ g) : ‖c‖ ≤ 1 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hne
  have hg' : 0 < ‖φ g‖ := norm_pos_iff.2 hg
  by_contra hlt
  have hm : ∀ m : ℕ, φ (z ^ m * g) = c ^ m * φ g := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, h, ih, pow_succ', mul_assoc]
  obtain ⟨m, hm'⟩ := pow_unbounded_of_one_lt (C / ‖φ g‖) (not_le.1 hlt)
  have := hC (z ^ m * g)
  rw [hm, norm_mul, norm_pow] at this
  rw [div_lt_iff₀ hg'] at hm'
  exact absurd this (not_le.2 hm')

theorem scal_eq (a : (Ad K)ˣ) : GeneralLinearGroup.scalar (Fin n) a = blockScalarDiagonal n a := Units.ext (by
  show Matrix.scalar (Fin n) a.val = diagonal _
  rw [Matrix.scalar_apply]
  congr 1
  funext c
  rw [if_pos c.2])

theorem central {φ : G K n → ℂ} (hφ : IsCuspForm φ) (a : (Ad K)ˣ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, φ (GeneralLinearGroup.scalar (Fin n) a * g) = c * φ g := by
  obtain ⟨C, hC⟩ := hφ.bdd
  obtain ⟨c, hc⟩ := hφ.cen a
  obtain ⟨c', hc'⟩ := hφ.cen a⁻¹
  rw [← scal_eq] at hc hc'
  refine ⟨c, ?_, hc⟩
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hφ.ne
  have e : c' * c = 1 := by
    have h1 := hc' (GeneralLinearGroup.scalar (Fin n) a * g)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, hc, ← mul_assoc] at h1
    exact (mul_right_cancel₀ hg (by rw [one_mul]; exact h1)).symm
  have l1 := norm_le_one hφ.ne hC hc
  have l2 := norm_le_one hφ.ne hC hc'
  have e2 : ‖c'‖ * ‖c‖ = 1 := by rw [← norm_mul, e, norm_one]
  have : 0 ≤ ‖c‖ := norm_nonneg _
  nlinarith [norm_nonneg c']
end HeckeSumCosetOrbit
end RamanujanSelberg
end
end
