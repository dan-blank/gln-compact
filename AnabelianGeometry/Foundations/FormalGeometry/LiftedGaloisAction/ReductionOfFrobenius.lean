import Mathlib
import AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.GaloisActionStatements
import AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.Part01
import AnabelianGeometry.Foundations.Algebra.WittLift.Monic

noncomputable section

namespace PadicSections
namespace G
namespace ActExB2

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K]
  {om : TeichmullerMapData k p} {q κ : ℕ} {Fs : Finset k} {Fb : Polynomial (Polynomial k)}
  {rd : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* K}

theorem const_fix [Finite k] (hq : q = Nat.card k)
    (hker : ∀ a, rd a = 0 ↔ a ∈ Ideal.span {(p : LevelAdjoinRootRing om q (κ + 1) Fs Fb)})
    (ht : ∀ a : k, rd (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k K a) (c : WittLevelRing om q (κ + 1)) :
    rd (algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb) c) ∈ (algebraMap k K).range := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ActExA.const_range om q hq
    ((rd.comp (algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb))).comp (Ideal.Quotient.mk _))
    ?_ (fun a => ht a) w
  have h0 := (hker _).2 (Ideal.mem_span_singleton_self (p : LevelAdjoinRootRing om q (κ + 1) Fs Fb))
  rw [← map_natCast (algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb)),
    ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ (κ + 1)}))] at h0
  exact h0

end ActExB2
end G
end PadicSections
