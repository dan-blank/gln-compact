import ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.RestrictionOfLifts
import ArtinConjecture.GaloisFields.Statements.Automorphy.ConnectConjugation
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.Loc
noncomputable section
namespace ArtinGaloisProofs.B3pre2

def ExistsTowerUnramifiedOffP : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
  (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (E : LocalLiftingRing.Cf p) (r₀ r₁ : AbsGaloisRat → GL (Fin p) (LocalLiftingRing.OE E)), d9.Claims → Lifts d9 E r₀ r₁ →
  ∃ (m : ℕ) (t : ℕ → Fld), Tower p d5.T d5.T' (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk ⊔ d9.F) d9.F m t ∧
    UnrOff (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (t m) (fun P => (p : Zb) ∈ P) r₁ ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → LieOverSamePlace d2.E P d3.P →
      Connect (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (t m)) P (LocalLiftingRing.push (ArtinGalois.Lift.toPadicIntegralClosure E) r₀) (LocalLiftingRing.push (ArtinGalois.Lift.toPadicIntegralClosure E) r₁)

def AuxiliaryPlacesStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
  (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), d6.Claims → d9.Claims →
  ∃ V : Finset (Ideal Zb), Places p (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) d9.F V ∧ ∀ P ∈ V, LieOverSamePlace d2.E P d3.P

def LiftUnramifiedOffP : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
  (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (E : LocalLiftingRing.Cf p) (r₀ r₁ : AbsGaloisRat → GL (Fin p) (LocalLiftingRing.OE E)), d8.Claims → Lifts d9 E r₀ r₁ →
  UnrOff (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F (fun P => (p : Zb) ∈ P) r₀

theorem unrOff_push {n : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {δ : Qb} {F : Fld}
    {S : Ideal Zb → Prop} {r : AbsGaloisRat → GL (Fin n) A} (h : UnrOff δ F S r) : UnrOff δ F S (LocalLiftingRing.push f r) := by
  intro P hP hS g hg
  obtain ⟨h1, h2⟩ := h P hP hS g hg
  refine ⟨?_, h2⟩
  simp only [LocalLiftingRing.push, h1, map_one]

theorem finiteDimensional_quadraticExtension {δ : Qb} {F : Fld} (h : FiniteDimensional ℚ F) : FiniteDimensional ℚ (kF δ F) := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {δ}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) δ)
  exact IntermediateField.finiteDimensional_sup F _

end ArtinGaloisProofs.B3pre2
