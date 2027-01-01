import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.RestrictionCorestriction
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.ConeExponentials
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor
import ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {K' K'' : PField p} [FiniteDimensional ℚ_[p] K']
  {R n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] {s t : Weil p}

section
variable [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] {ρ : ContinuousWeilRep K R n} {ρ' : ContinuousWeilRep K' R n}

theorem IsPeriod.exact {ρ₁ : ContinuousWeilRep K R m} {ρ₂ : ContinuousWeilRep K R k} {X : Matrix n m R} {Y : Matrix k n R}
    (a : IsPeriod (X.map (algebraMap R _)) ρ₁ ρ) (b : IsPeriod (Y.map (algebraMap R _)) ρ ρ₂) (i : Function.Injective X.mulVec)
    (e : Function.Exact X.mulVec Y.mulVec) (s : Function.Surjective Y.mulVec) : Function.Exact a.mul b.mul :=
  Pull.exact a b i e s

end

variable [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  {δ : Kˣ →ₜ* Rˣ} {δ' : K'ˣ →ₜ* Rˣ} {j : K →ₐ[ℚ_[p]] K'}

variable (p) in
include p in
theorem Pull.isUnit_nat (n : ℕ) (h : n ≠ 0) : IsUnit (n : R) :=
  map_natCast (algebraMap (PadicAlgCl p) R) n ▸ (Nat.cast_ne_zero.2 h).isUnit.map _

theorem Pull.exp_zero (F : Frame K) (hp : p ≠ 2) {σ : Emb p K} (h : wt δ σ = ((0 : ℕ) : R)) : F.exp δ σ = 0 := by
  obtain ⟨x, c, pol, one⟩ := F.exists_isPolar hp h
  rw [← one_smul R (F.exp δ σ), ← one, ← F.cls_isPolar hp h pol, cls_eq_zero (F.isPolar_mem hp pol)]
  exact ⟨fun _ => x, funext₂ fun w _ => by simpa [cob_apply, tw_apply] using (pol w).symm⟩

theorem Conj.pull_injective {ρ : ContinuousWeilRep K R n} {ρ' : ContinuousWeilRep K' R n} (h : Conj s ρ ρ') : Function.Injective h.pull :=
  Pull.injective (Pull.isUnit_nat p) h

end ArtinSoluble.L.Blk
