import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SemilinearExtension
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Projection

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Filter Topology IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CurveTowers
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles continuous_and_cocycle_of_mem_Zc₂)
open ProPGrothendieck.AbsoluteGenusZero.N (GaloisGroupOverLine)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {X : Mx (cy p K Ω) g n P E} {ι : Ω →+* Qb p} {Y : LocalTripod X ι}
  {F : Type} [Field F] [Algebra (Qb p) F] {u : F} {r : Ge (Qb p)⟮u⟯ →* Y.D} {k : IntermediateField ℚ_[p] (Qb p)} {f : GaloisGroupOverLine k u →* E} {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p}
variable (r f π) in
def k1L : Prop := FiniteDimensional ℚ_[p] k ∧ Continuous f ∧ ∀ γ, (f γ, π γ) ∈ PairsOverPlace X.π.toMonoidHom ι ∧ (∀ c, γ (algebraMap _ F c) = algebraMap _ F (π γ c)) ∧ ActsByRelation r γ.toRingEquiv fun d d' => ActionSendsTo X (f γ) (Y.i d) (Y.i d')
variable [IsAlgClosed F] (fd : IsTripodField Y u r)
include fd
variable (p2 : p ≠ 2) (l : k1L r f π)
include l
include p2
end ProPGrothendieck.MotivicMarkedExtensions.G
