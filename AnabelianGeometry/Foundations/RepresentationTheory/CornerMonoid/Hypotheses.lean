import AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.LeastRankIdempotent
import AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.CornerTopology

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel IdempotentCornerMaps

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

structure HzkBtG_Hyp (Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : Model W0 (p : W0) (SiV X))
    (G PP : Type) (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ) (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ) : Prop where
  hd : Md.IsNonemptyWordModel
  hu : Mu.IsNonemptyWordModel
  ht : Mt.IsNonemptyWordModel
  hv : Mv.IsNonemptyWordModel
  hch : ∀ g d, ch g d ^ (qq X - 1) = 1
  hla : ∀ P d, la P d ^ (qq X - 1) = 1
  hfw : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ) ∧ IsLocalRing (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ)
  hf0 : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W0 (p : W0) κ) ∧ IsLocalRing (PowerQuotientRing W0 (p : W0) κ)
  hcw : IsAdicComplete (Ideal.span {(p : WittRingOfSource X om)}) (WittRingOfSource X om)
  hc0 : IsAdicComplete (Ideal.span {(p : W0)}) W0
  hk0 : IsField (PowerQuotientRing W0 (p : W0) 1)
  fin : ∀ κ, Finite (JointLevelMonoid Md Mu Mt Mv G PP κ)

variable {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
  {G PP : Type} {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
  (H : HzkBtG_Hyp Md Mu Mt Mv G PP ch la)

def JointWordImage : ∀ κ, List (LetterTuple X) → JointLevelMonoid Md Mu Mt Mv G PP κ :=
  JointLevelWordImage H.hd H.hu H.ht H.hv ch la H.hch H.hla

theorem exists_idempotent_jointWordImage_rank [NeZero (qq X)] (j : Fin X.J) :
    ∃ n, ∃ e : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ, FFa (JointWordImage H) (Slj X j) e ∧
      (∀ κ, e κ * e κ = e κ) ∧ LevelOneTotalRank e = n :=
  haveI := H.fin
  exists_idempotent_wordClosure_levelOneTotalRank H.hd H.hu H.ht H.hv ch la H.hch H.hla j

def MinRankIdempotent [NeZero (qq X)] (j : Fin X.J) : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_idempotent_jointWordImage_rank H j)).choose

end

end Hzk
end G
end PadicSections
