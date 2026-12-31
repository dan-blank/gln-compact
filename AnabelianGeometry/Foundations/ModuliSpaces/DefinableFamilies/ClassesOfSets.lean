import Mathlib
import AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.PointCountsPRank
import AnabelianGeometry.Foundations.Statements.MarkedCurves.DefinableFunctions
import AnabelianGeometry.Foundations.Statements.Indicators.Defs
import AnabelianGeometry.Foundations.Families.CurveModels.PrincipalDivisorFamilies

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical LabelledCurveModuli B FrattiniFrame

variable (Φ : Fa) (r m : ℕ) (Q : Type) [Group Q]
abbrev lab {i : Φ.I} (P : Fin r → Φ.UnlabelledPlace i) : Fin (Φ.n + 1 + r) → HPlace Φ.k (Φ.X i).L := Fin.append (Φ.X i).S fun a => (P a).1
def fam : Fam where
  I := {q : Σ i, Σ P : Fin r → Φ.UnlabelledPlace i, towerGaloisGroup₂ Φ.k (Φ.X i).L (Φ.X i).A Φ.l (Set.range (lab Φ r P)) →* Q //
    Function.Injective q.2.1 ∧ Function.Surjective q.2.2 ∧ q.2.2.ker = frattiniSeries₂ _ Φ.l m}
  k := Φ.k
  L q := (Φ.X q.1.1).L
  A q := (Φ.X q.1.1).A
  p := Φ.p; g := Φ.g; l := Φ.l; n := Φ.n + 1 + r; m := m; b := Φ.b; Q := Q
  S q := lab Φ r q.1.2.1
  nu q := q.1.2.2
  ze q := Φ.ζ q.1.1
variable {Φ r m Q} (c : CA Φ) (C : Sp c.amb) (cl : ∀ i, PointedCover Φ Q r 0 Fin.elim0 i → C.Y i)
abbrev Bs' (s : ℕ) : Sp c.amb := ((c.pl.pi r).prod C).prod (c.pl.pi s)
def LiesUnderObject (s : ℕ) (o : MarkedFamilyMember (fam Φ r m Q)) (y : Σ i, (Bs' (r := r) c C s).Y i) : Prop := ∃ (h : o.s = s) (q : PointedCover Φ Q r 0 Fin.elim0 o.i.1.1)
  (u : Fin s → Φ.UnlabelledPlace o.i.1.1), y = ⟨o.i.1.1, (fun a => .inr (o.i.1.2.1 a), cl _ q), fun a => .inr (u a)⟩ ∧
  (∀ a, (u a).1 = o.P (Fin.cast h.symm a)) ∧ ∀ σ σ', (∀ t, ((σ' t : twT _ _ _ _ _) : (Φ.X o.i.1.1).A) = σ (t : (Φ.X o.i.1.1).A)) → q.μ σ = o.i.1.2.2 σ'
def HB' (P : ∀ (Φ : Fa) (r m : ℕ) (Q : Type) [Group Q] (c : CA Φ) (C : Sp c.amb) (_ : ∀ i, PointedCover Φ Q r 0 Fin.elim0 i → C.Y i), Prop) : Prop :=
  ForAllValidFamilies fun Φ c => ∀ (r m : ℕ) (Q : Type) [Group Q] [Finite Q], IsPGroup Φ.l Q → ∀ C cl, IsCoverClassSpace c C cl → P Φ r m Q c C cl
def H3 : Prop := HB' fun Φ r m Q _ c C cl => ∀ s, ∀ ta ∈ definableFunctionRing (fam Φ r m Q) s,
  Ind (Bs' (r := r) c C s) Φ.p fun i => {y | ∃ o, LiesUnderObject c C cl s o ⟨i, y⟩ ∧ ta o = 0}
def Fn (Φ : Fa) (d : ℕ) (f : ∀ i, (Φ.X i).L) : Prop := 2 * Φ.g < d ∧ ¬ Φ.l ∣ d ∧
  ∀ i, f i = Φ.x i d + algebraMap Φ.k _ (1 - valAt ((Φ.X i).S 1) (Φ.x i d))
end FixedPointSeriesCongruence
end G
end PadicSections
