import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Defs
open Polynomial
noncomputable section
namespace MoretBaillyTheory
def ArithmeticGaloisGroup (F : Type) [Field F] (Fb : Type) [Field Fb] [Algebra F Fb] : Subgroup (RingAut (AlgClosureRatFunc Fb)) where
  carrier := {g | ∀ p : F[X], g (algebraMap Fb[X] (AlgClosureRatFunc Fb) (p.map (algebraMap F Fb))) =
    algebraMap Fb[X] (AlgClosureRatFunc Fb) (p.map (algebraMap F Fb))}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb p := by
    show a (b _) = _
    rw [hb p, ha p]
  inv_mem' {a} ha p := by
    show a.symm _ = _
    rw [RingEquiv.symm_apply_eq, ha p]
def DecOn {K : Type} [Field K] {a : K} (p : PlaceOverPoint₂ a) (g : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K) (s : Set K) (σ : K → K) : Prop :=
  (∀ z, g z ∈ p.O ↔ z ∈ p.O) ∧ ∀ c ∈ s, g (algebraMap K[X] (AlgClosureRatFunc K) (C c)) = algebraMap K[X] (AlgClosureRatFunc K) (C (σ c))
end MoretBaillyTheory
