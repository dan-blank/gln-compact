import AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.FiniteLevelMonoid
import AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.MinimalIdempotentFamily
import AnabelianGeometry.Foundations.Families.IdempotentTower.PeriodicPowers

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel IdempotentCornerMaps

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}
  {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)} {G PP : Type}
  (hd : Md.IsNonemptyWordModel) (hu : Mu.IsNonemptyWordModel) (ht : Mt.IsNonemptyWordModel) (hv : Mv.IsNonemptyWordModel)
  (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ) (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ)
  (hch : ∀ g d, ch g d ^ (qq X - 1) = 1) (hla : ∀ P d, la P d ^ (qq X - 1) = 1)

def LevelOneTotalRank (g : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ) : ℕ :=
  Module.finrank (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) 1) (LinearMap.range (JointFirstComponent (g 1))) +
  Module.finrank (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) 1) (LinearMap.range (JointSecondComponent (g 1))) +
  Module.finrank (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) 1) (LinearMap.range (JointThirdComponent (g 1))) +
  ∑ j' : Fin X.J, Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (JointTargetComponent (g 1) j'))

def ConstantTopLetter [NeZero (qq X)] : LetterTuple X := fun _ => ⟨qq X - 1, by
  have := NeZero.ne (qq X); omega⟩

theorem constantTopLetter_mem [NeZero (qq X)] (j : Fin X.J) : ConstantTopLetter (X := X) ∈ Slj X j := by
  refine ⟨?_, fun j' _ => ?_⟩
  · right; right; right
    exact ⟨rfl, rfl, rfl⟩
  · right; right
    exact ⟨rfl, rfl⟩

theorem exists_idempotent_wordClosure_levelOneTotalRank [NeZero (qq X)] [∀ κ, Finite (JointLevelMonoid Md Mu Mt Mv G PP κ)] (j : Fin X.J) :
    ∃ n, ∃ e : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ, FFa (JointLevelWordImage hd hu ht hv ch la hch hla) (Slj X j) e ∧
      (∀ κ, e κ * e κ = e κ) ∧ LevelOneTotalRank e = n := by
  have h4 := (FinitePowFactorialPeriod.idempotent_periodic_powers (LetterTuple X) (JointLevelMonoid Md Mu Mt Mv G PP) (JointLevelWordImage hd hu ht hv ch la hch hla)
    (jointLevelWordImage_append hd hu ht hv ch la hch hla) (Slj X j))
  obtain ⟨e, he, hee, -⟩ := h4.2.2.2 _ (h4.1 [ConstantTopLetter] (by simp)
    (fun d hd => by rw [List.mem_singleton.1 hd]; exact constantTopLetter_mem j))
  exact ⟨_, e, he, hee, rfl⟩

variable (hfw : ∀ κ, 1 ≤ κ → Finite (Wkk X om κ) ∧ IsLocalRing (Wkk X om κ))
  (hf0 : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W0 (p : W0) κ) ∧ IsLocalRing (PowerQuotientRing W0 (p : W0) κ))

end

end Hzk
end G
end PadicSections
