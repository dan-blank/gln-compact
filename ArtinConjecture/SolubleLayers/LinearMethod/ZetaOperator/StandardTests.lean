import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTests.Equivariance
import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Operator
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ']
  {𝔭 : Periods Q} {X : Frame Q K 𝒦} (Z : Zeta F N 𝔭 X) [Algebra (Witt p) R] {L : Level K N R δ} {L' : Level K N R δ'} {A : Aux p K} {ϰ : L.U →* Rˣ} {ϰ' : L'.U →* Rˣ} {χ : (FiniteAdeles₈ K)ˣ →* R}

theorem Level.IsStd.isReg (h : L.IsStd p A.S ϰ) : IsReg A.cut A.S (A.fn ϰ) := StandardTests.isReg h

theorem Aux.map_fn {R' : Type} [CommRing R'] (j : R →+* R') {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (ϰ : U →* Rˣ) :
    j ∘ A.fn ϰ = A.fn ((Units.map j.toMonoidHom).comp ϰ) := by
  have e (q : R) : IsUnit q → j (Ring.inverse q) = Ring.inverse (j q) := by
    rintro ⟨u, rfl⟩; rw [Ring.inverse_unit]; exact (Ring.inverse_unit (u.map j.toMonoidHom)).symm
  refine funext fun x => (j.map_mul _ _).trans (congrArg₂ _ ?_ ?_)
  · obtain ⟨u, e⟩ | n := em (∃ u : U, u.1.val = pr A.S x)
    · rw [← e, StandardTests.ext0_nebentypusIndicator_val, StandardTests.ext0_nebentypusIndicator_val]; rfl
    · rw [StandardTests.ext0_nebentypusIndicator_eq_zero _ n, StandardTests.ext0_nebentypusIndicator_eq_zero _ n, j.map_zero]
  · simp only [outside, apply_ite j, StandardTests.smoothing_eq, map_sum, j.map_mul, j.map_pow, j.map_neg, j.map_one, j.map_zero, e _ (StandardTests.isUnit_norm R A), map_natCast]

variable [Algebra (Z2 p) R] [TopologicalSpace R] [IsRing p R]

theorem Frame.IsVec.isTest {t : Pole p (Idx F N) → Matrix δ' δ R} (ht : X.IsVec L L' χ t) (h : L.IsStd p A.S ϰ) (h' : L'.IsStd p A.S ϰ')
    (e : A.fn ϰ' = A.fn ϰ) (hχ : IsTwist p A.S χ) : X.IsTest L L' A.cut A.S χ (A.fn ϰ') t := by
  refine ⟨h'.isReg, hχ, ht.null, fun u u' x α => ?_⟩
  have z (a : FiniteAdelicGeneralLinear₂ K N) : part (tame p K) (part (tame p K)ᶜ a) = 1 := by rw [AdelicRules.part_part, Set.inter_compl_self, AdelicRules.part_empty]
  rw [StandardTests.fn_right h', e, StandardTests.fn_left h, StandardTests.σ_split h, StandardTests.σ_split h', ← ht.eqv (StandardTests.pt h (tame p K)ᶜ u) (StandardTests.pt h' (tame p K)ᶜ u') (z _) (z _) α]
  simp only [MonoidHom.map_mul, StandardTests.χ_split h hχ, StandardTests.χ_split h' hχ, StandardTests.coe_pt, Frame.act, X.mulMat_part, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have k (a b : Rˣ) (c f : R) : c * (b⁻¹.val * (a⁻¹.val * f)) * (a * b) = f * c := by linear_combination c * f * b⁻¹.val * b * a.inv_mul + c * f * b.inv_mul
  rw [k]

end ArtinSoluble.L.Op
