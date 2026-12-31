import Functoriality.SmallRank.EllipticCurves.Conductor.SatakeTransport
import Functoriality.SmallRank.EllipticCurves.Conductor.PotentiallyGood
import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.ConstantTraceCosets
open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.EllipticConductor.WeilDeligneConductor.WeilDeligneTrivialLFactor
variable {x : Pt} {n : ℕ}

theorem weil0 : T.Weil := LocalCoefficients.Loc.WeilGroupRankOne.weil

theorem mem_inv (V : WeilDeligneRep₂ x.k x.P ℂ n) (u : Fin n → ℂ) :
    u ∈ V.inv ↔ ∀ σ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P → V.ρ σ *ᵥ u = u := by
  simp only [WeilDeligneRep₂.inv, Submodule.mem_iInf, LinearMap.mem_ker]
  refine forall_congr' fun σ => forall_congr' fun _ => ?_
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

theorem fin_idx {K : Fld} (fK : FiniteDimensional ℚ K) : (Gal K).FiniteIndex := by
  have : Finite (G ⧸ Gal K) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal K)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem pow_mem_gal {K : Fld} (fK : FiniteDimensional ℚ K) (h : G) : ∃ t : ℕ, t ≠ 0 ∧ h ^ t ∈ Gal K := by
  have := fin_idx fK
  obtain ⟨t, t0, -, ht⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := Gal K)) h
  exact ⟨t, t0.ne', ht⟩

theorem sum_zero (V : WeilDeligneRep₂ x.k x.P ℂ n) (hi : V.inv = ⊥) {N : Fld} (fN : FiniteDimensional ℚ N)
    (h1 : ∀ w : x.W, (w : G) ∈ LocalInertiaGroup x.k x.P ⊓ Gal N → V.ρ w = 1) : ∑ᶠ g : InertiaQuotientGroup x N, ch V.ρ g.out = 0 := by
  have := fin_idx fN
  have : Finite (InertiaQuotientGroup x N) := Subgroup.finite_quotient_of_finiteIndex
  have : Fintype (InertiaQuotientGroup x N) := Fintype.ofFinite _
  let r : LocalInertiaGroup x.k x.P →* Mat n ℂ := V.ρ.comp (Subgroup.inclusion (weil0.le x).1)
  have rc : ∀ g : LocalInertiaGroup x.k x.P, ch V.ρ g = (r g).trace := fun g => by
    rw [ch, subgroupExtendByZero_of_mem₂ _ ((weil0.le x).1 g.2)]; rfl
  have rH : ∀ h : (Gal N).subgroupOf (LocalInertiaGroup x.k x.P), r h = 1 := fun h =>
    h1 ⟨_, (weil0.le x).1 h.1.2⟩ ⟨h.1.2, Subgroup.mem_subgroupOf.1 h.2⟩
  have ro : ∀ a : LocalInertiaGroup x.k x.P, r ((a : InertiaQuotientGroup x N).out) = r a := fun a => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul ((Gal N).subgroupOf (LocalInertiaGroup x.k x.P)) a
    rw [e, map_mul, rH, mul_one]
  set S : Mat n ℂ := ∑ g : InertiaQuotientGroup x N, r g.out with hS
  have inv : ∀ σ : LocalInertiaGroup x.k x.P, r σ * S = S := fun σ => by
    rw [hS, Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp (MulAction.toPerm σ)]
    refine Finset.sum_congr rfl fun g _ => ?_
    have e : ((σ * g.out : LocalInertiaGroup x.k x.P) : InertiaQuotientGroup x N) = MulAction.toPerm σ g := by
      conv_rhs => rw [← QuotientGroup.out_eq' g]
      rfl
    rw [← map_mul, ← ro (σ * g.out), e]
  have S0 : S = 0 := by
    refine Matrix.mulVec_injective (funext fun u => ?_)
    have : S *ᵥ u ∈ V.inv := (mem_inv V _).2 fun σ hσ => by
      have := inv ⟨σ, hσ⟩
      rw [Matrix.mulVec_mulVec]
      exact congrArg (· *ᵥ u) this
    rw [hi] at this
    simpa using this
  rw [finsum_eq_sum_of_fintype]
  simp only [rc]
  rw [← Matrix.trace_sum, ← hS, S0, Matrix.trace_zero]

end TotallyRealModularity.EllipticConductor.WeilDeligneConductor.WeilDeligneTrivialLFactor
