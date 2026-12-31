import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Representations
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.GroupInduction
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.GroupDatum
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Pushforward
import AnabelianGeometry.Foundations.Statements.GenericTower.FrobeniusPush

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace MultiplicityOne₂
open B FrattiniFrame

def TowerGroupProLFinitelyGenerated : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)), twHypS S → S.Nonempty → CgProL l (towerGaloisGroup₂ C.k C.L C.A l S) ∧ IsTopologicallyFG₃ (towerGaloisGroup₂ C.k C.L C.A l S) ∧
    (∀ m, IsOpen (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ C.k C.L C.A l S) l m : Set (towerGaloisGroup₂ C.k C.L C.A l S))) ∧ (⨅ m, FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ C.k C.L C.A l S) l m) = ⊥ ∧
    ∀ z : towerGaloisGroup₂ C.k C.L C.A l S, (∀ y, z * y = y * z) → z = 1
def HasFullDatumAt {l n : ℕ} (C : Cv l) (S : Set (HPlace C.k C.L)) (lab : Fin n → HPlace C.k C.L) (Q : ℕ)
    (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S) (y : HPlace C.k C.L) (f : SdFull l) (eb : DatumQuotientGroup f.D ≃ₜ* towerGaloisGroup₂ C.k C.L C.A l S) : Prop :=
  ∃ (z : ℕ → C.k) (W : towerPlace C.k C.L C.A l (insert y S)) (Wc : Fin f.D.r → towerPlace C.k C.L C.A l (insert y S))
    (ed : f.D.E ≃ₜ* towerGaloisGroup₂ C.k C.L C.A l (insert y S))
    (php : twT C.k C.L C.A l (insert y S) ≃+* twT C.k C.L C.A l (insert y S)) (hr : f.D.r = n),
    towerDatumHypotheses S y z W Wc ∧ isTowerDatum z W Wc f.D ed rfl eb ∧ (∀ i, CurveTraceFormula.lies (Wc i) (lab (Fin.cast hr i))) ∧
    twFrob Q php ∧ W.1.comap php.toRingHom = W.1 ∧
    (∀ (u : twT C.k C.L C.A l S) (u' : twT C.k C.L C.A l (insert y S)), (u' : C.A) = (u : C.A) → (php u' : C.A) = (ph u : C.A)) ∧
    (∀ g g', twIsConj php (ed g) (ed g') → f.rho 1 1 g = g') ∧ (∀ g, twIsConj ph (eb g) (eb (f.ph g))) ∧ f.q = Q
end MultiplicityOne₂
end G
end PadicSections
