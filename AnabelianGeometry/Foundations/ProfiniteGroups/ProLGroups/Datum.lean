import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Pushforward
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FaithfulAction
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.TorsionFree

namespace PadicSections
namespace G

variable {l : ℕ}

def QuotientTotallyDisconnected (l : ℕ) : Prop := ∀ D : SdDatum l, TotallyDisconnectedSpace (DatumQuotientGroup D)

def QuotientIsProL (l : ℕ) : Prop := ∀ D : SdDatum l, CgProL l (DatumQuotientGroup D)

def CharacterCountPrimePowOfLifting (l : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G], l.Prime → CgProL l G → CgLift l G →
    ∀ H : Subgroup G, IsOpen (H : Set G) → ∀ r : ℕ, CgD l H r → ∀ c : ℕ, 1 ≤ c → HasCharacterRankAtPower l H c r

theorem cgSd_G2 (D : SdDatum l) (hl : l.Prime) (hrk : characterLiftRankFormula D) (hTd : QuotientTotallyDisconnected l)
    (hPL : QuotientIsProL l) (hDc : CharacterCountPrimePowOfLifting l) (hO : FiniteOrbitOpenCentralizer) (hS : OpenSubgroupsSeparateOne)
    (hSt : StableOpenNormalSubgroup l) (hT : TransferRankLe l) (hI : OpenSubgroupFiniteIndex) : InfiniteOpenConjugates (DatumQuotientGroup D) := by
  haveI := hTd D
  obtain ⟨hL, ⟨m, hm, hd⟩, -, -⟩ := hrk
  have hR : OpenSubgroupRankFormula l (DatumQuotientGroup D) :=
    ⟨_, m, hm, fun H hH c hc => hDc _ hl (hPL D) hL H hH _ (hd H hH) c hc⟩
  have h0 := hd ⊤ isOpen_univ
  exact infiniteOpenConjugates_of_faithful hO hS (cgFaithful_of hl (hPL D) h0 hSt hT hI hR)

end G
end PadicSections
