import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part11
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part22
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.FreeBasis
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.StandardCusps.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.LayerTower.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.TowerLemmas
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Homomorphisms
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SemilinearExtension
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.RootExponent
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.LargerConstantsAction.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedLine.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.CharacterStabilizer
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.FiniteOrderCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions MulAut
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles mem_Zc_iff_continuous_cocycle)
open AbsoluteGrothendieck.L0 (Qb)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {X : Mx (cy p K Ω) g n P E} {ι : Ω →+* Qb p} {Y : LocalTripod X ι}
variable (Y) in
structure TailLayer where
  q : ℕ
  q3 : 2 < q
  α : P →* Multiplicative (ZMod q)
  a : P
  (A b : α.ker)
  u : ℤ_[p]ˣ
  i : Y.D →* α.ker
  lc : IsLocallyConstant α
  aa : α a = ofAdd 1
  hi : ∀ d, (i d).1 = Y.i d
  hA : A.1 = a ^ q
  f0 : ThirdAuxCondition p ![a, b, Y.i (Y.c 1)]
  fv : ThirdAuxCondition p fun j : Option (Fin 2 × Fin q) => j.elim A fun j => conjNormal (a ^ j.2.1) (![b, i (Y.c 1)] j.1)
  c0 : i (Y.T.c 0 (ofAdd u.1)) = conjNormal a b * b⁻¹
  cu : ∀ y, y ∈ ⋃₀ CuspGroups₄ X.S ↔ ∃ k ≠ 0, ∃ t, IsConj (Y.i (Y.T.c k t)) y
  lo : ∀ᶠ σ in 𝓝 1, ∃ e, (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι ∧ ActionSetCondition X e (Set.range Y.i) ∧ ActionSetCondition X e (closure (Subgroup.closure {a, b.1} : Set P))
namespace TailLayer
variable (Z : TailLayer Y)
instance : NeZero Z.q := ⟨Z.q3.ne_bot⟩
abbrev O := Z.α.ker
abbrev x := Z.i (Y.c 1)
def T : Subgroup P := (Subgroup.closure {Z.a, Z.b.1}).topologicalClosure
def w (j : Option (Fin 2 × Fin Z.q)) : Z.O := j.elim Z.A fun j => conjNormal (Z.a ^ j.2.1) (![Z.b, Z.x] j.1)
def ok (k : Fin 2) (j : Option (Fin 2 × Fin Z.q)) : Prop := ∀ i, j = some (1, i) → i.1 ≠ 0 ∧ i.1 ≠ k + 1
def R (k : Fin 2) : Subgroup P := (Subgroup.closure ((fun j => (Z.w j).1) '' {j | Z.ok k j})).topologicalClosure
omit [Pf E]
instance : CompactSpace Z.O := isCompact_iff_compactSpace.1 (Z.lc.isClosed_fiber 1).isCompact
def PreservesLayerAndMarks (e : E) : Prop := (∀ y, Z.α (KernelConj X e y) = Z.α y) ∧ (p : ℤ_[p]) ∣ cy p K Ω (X.π e) - 1 ∧ ∀ k ≠ 0, ∃ o ∈ Z.O, KernelConj X e (Y.i (Y.c k)) = o * Y.i (Y.T.c k (ofAdd (cy p K Ω (X.π e) : ℤ_[p]))) * o⁻¹
variable [Pf E] {Z} {e : E} (h : Z.PreservesLayerAndMarks e)
def κ : Z.O →* Z.O := ((KernelConj X e).toMonoidHom.comp Z.O.subtype).codRestrict _ fun y => (h.1 y).trans y.2
include h
end TailLayer
end ProPGrothendieck.MotivicMarkedExtensions.G
