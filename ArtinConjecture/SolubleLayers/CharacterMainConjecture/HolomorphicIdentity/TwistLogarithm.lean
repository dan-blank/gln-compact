import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Sequences
import ArtinConjecture.SolubleLayers.PadicPeriods.SenTheorem
import ArtinConjecture.SolubleLayers.PadicPeriods.Continuity

noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.Dn
open Filter Topology
open PadicHodge (Qp Γ)
open P (padicLogarithm)
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {L : LimitField p} {T : Set (Place p)} {F : Z.Flip B} {τ g h : GQ}
  {χ ψ η : Z.Twist L} {σ : Type} [Fintype σ] {γ : Z.Coords L σ} {u : σ → Qp p} {t : Qp p}

def lg (χ : Z.Twist L) (g : L.toSubgroup) : Qp p := padicLogarithm (χ g : Qp p)

structure IsTorus (η : Z.Twist L) (γ : Z.Coords L σ) (u : σ → Qp p) : Prop where
  indep : LinearIndependent ℚ_[p] u
  eq : ∀ g, lg η g = ∑ i, ((γ g).toAdd i : ℚ_[p]) • u i

theorem artin {k K : Type} [Field k] [Field K] [Algebra k K] [IsGalois k K] {u : σ → K} (hu : LinearIndependent k u) (S : Finset σ)
    (a : σ → K) (supp : ∀ i ∉ S, a i = 0) (h : ∀ s : Gal(K/k), ∑ i, u i * s (a i) = 0) : ∀ i, a i = 0 := by
  classical
  induction S using Finset.induction_on generalizing a with
  | empty => simpa using supp
  | insert j S _ ih =>
    suffices a j = 0 from ih a (by grind) h
    by_contra ne
    choose c hc using fun i => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (a i / a j)).2 fun t => sub_eq_zero.1 <|
      ih (fun i => t (a i / a j) - a i / a j) (fun i m => by by_cases e : i = j <;> [simp [e, ne]; simp [supp i (by simp [e, m])]])
        (fun s => by simp [mul_sub, ← mul_div_assoc, ← Finset.sum_div, h, show ∑ i, u i * s (t (a i)) = 0 from h (s * t)]) i
    have := Fintype.linearIndependent_iff.1 hu c (by
      simp [Algebra.smul_def, hc, mul_comm _ (u _), ← mul_div_assoc, ← Finset.sum_div, show ∑ i, u i * a i = 0 from h 1]) j
    simpa [this, ne] using hc j

end ArtinSoluble.C.Mix.HolomorphicIdentity.Dn
