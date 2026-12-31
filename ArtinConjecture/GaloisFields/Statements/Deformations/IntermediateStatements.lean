import ArtinConjecture.GaloisFields.Statements.Automorphy.RamificationBreaks
import ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
import ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.IntegralForms
import ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Statement
import Reciprocity.RegularWeight.Statements.EndStatements.ReciprocityFullCompatibility
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped NumberField Matrix Classical Pointwise
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BMid ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGalois.AutomorphyLiftingGlobalData
def OneLayerAnnihilation : Prop := AllSq fun p δ s F A _ J => ∀ (T : Finset ℕ) (F₀ : Fld) (V : Finset (Ideal Zb)) (D : Type) [CommRing D]
  (ρl : Ideal Zb → AbsGaloisRat → GL (Fin p) D) (f : D →+* A) (r : AbsGaloisRat → GL (Fin p) (A ⧸ J)), Ring.jacobson A * J = ⊥ → p ∉ T →
  (∀ l ∈ T, l.Prime) → FiniteDimensional ℚ F₀ → F₀ ≤ F → Places p δ s F₀ V →
  (∀ P ∈ V, LocHom δ (AutomorphyLiftingStatement.loc (kF δ F₀) P) (LocalLiftingRing.push f (ρl P))) → IsLift δ s F r → UnrOff δ F (fun P => (p : Zb) ∈ P) r →
  Std δ F₀ F V ρl ((Ideal.Quotient.mk J).comp f) r →
  ∃ (r' : AbsGaloisRat → GL (Fin p) A) (B : Finset ℕ), (∀ l ∈ B, l.Prime) ∧ Disjoint B T ∧ IsLift δ s F r' ∧ DeformationLinkStatements.Over (Gal F) J r' r ∧
    Std δ F₀ F V ρl f r' ∧ UnrOff δ F (fun P => (p : Zb) ∈ P ∨ ∃ l ∈ B, (l : Zb) ∈ P) r' ∧
    ∀ x : Matrix (Fin p) (Fin p) J, ∃ g ∈ Gal (kF δ F), (r' g).val = op J x
def RamificationRemoval : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (T T' B : Finset ℕ) (Fs F : Fld) (A : Type) [CommRing A]
  (r : AbsGaloisRat → GL (Fin p) A), 7 ≤ p → Ok δ s F → IsCompleteNoetherianLocal₅ p A → (∀ l ∈ T, l.Prime) → (∀ l ∈ B, l.Prime) → Disjoint B T →
  FiniteDimensional ℚ Fs → compositumField δ s F ≤ Fs ⊔ F → IsLift δ s F r →
  UnrOff δ F (fun P => (p : Zb) ∈ P ∨ ∃ l ∈ B, (l : Zb) ∈ P) r →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite ∧ ∀ g ∈ Ine P ⊓ Gal F, g δ = δ) →
  ∃ (m : ℕ) (t : ℕ → Fld), Tower p T T' Fs F m t ∧ Ok δ s (t m) ∧ UnrOff δ (t m) (fun P => (p : Zb) ∈ P) r ∧
    ∀ g ∈ Gal (kF δ F), ∃ g' ∈ Gal (kF δ (t m)), r g' = r g
def AuxiliaryDataForAllPrimeSets : Prop := ∀ (p : ℕ) [Fact p.Prime] (T T' : Finset ℕ) (Fs : Fld), (∀ l ∈ T, l.Prime) → LemmaB2_1 p T T' Fs

section
variable {d1 : I1} (d2 : I2 d1)
structure IsDihedralCocycle (p : ℕ) (c : AbsGaloisRat → ZMod p) (B : Finset (Ideal Zb)) : Prop where
  cocycle₃ : ∀ a ∈ Gal d2.kp, ∀ b ∈ Gal d2.kp, c (a * b) = c a + (d2.ω a : ZMod p) * c b
  cont : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal d2.kp, ∀ h ∈ Gal d2.kp ⊓ Gal F1, c (a * h) = c a
  atp : ∀ P, Data.Over p P → ∃ m : ZMod p, ∀ g ∈ DecompositionGroupAt P ⊓ Gal d2.kp, c g = (d2.ω g : ZMod p) * m - m
  ne : B.Nonempty
  ram : ∀ P ∈ B, P.IsMaximal ∧ (p : Zb) ∉ P ∧ DecompositionGroupAt P ⊓ Gal d2.kp ≤ Gal (d2.k' ⊔ cyc p) ∧ ∃ g ∈ Ine P ⊓ Gal d2.kp, c g ≠ 0
  unr : ∀ P : Ideal Zb, P.IsMaximal → (∀ P₀ ∈ B, ¬ LieOverSamePlace d2.kp P P₀) → ∀ g ∈ Ine P ⊓ Gal d2.kp, c g = 0
end
def AuxiliaryFieldExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2), ∃ c B, IsDihedralCocycle d2 p c B
def AnticyclotomicCharacterExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) c B (M₀ : Fld), IsDihedralCocycle d2 p c B →
  (∀ g, g ∈ Gal M₀ ↔ g ∈ Gal d2.kp ∧ c g = 0) → ∃ χ : Rep p 1, IsRep (d2.k ⊔ M₀) χ ∧
    (∃ a : ℕ, ∀ g ∈ Gal (d2.k ⊔ M₀), χ g ^ p ^ a = 1) ∧
    (∀ c', RegularReciprocity.St.IsComplexConjugationElement c' → ∀ g ∈ Gal (d2.k ⊔ M₀), χ (c' * g * c') = (χ g)⁻¹) ∧
    ∀ P : Ideal Zb, P.IsMaximal → ((∀ P₀ ∈ B, ¬ LieOverSamePlace d2.kp P P₀) → ∀ g ∈ Ine P ⊓ Gal (d2.k ⊔ M₀), χ g = 1) ∧
      ((∃ P₀ ∈ B, LieOverSamePlace d2.kp P P₀) → ∃ g ∈ DecompositionGroupAt P ⊓ Gal d2.k, ∃ h ∈ DecompositionGroupAt P ⊓ Gal (d2.k ⊔ M₀), χ (g * h * g⁻¹) ≠ χ h)
def SatOf {k : Type} [Field k] [NumberField k] {n : ℕ} (w : RamanujanSelberg.Pl k) (φ : RamanujanSelberg.G k n → ℂ) (a : Multiset ℂ) : Prop :=
  ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ RamanujanSelberg.Sat w ψ a
def FloorFin : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (Tw : ArtinGalois.FieldTowers.Tower2 k) (e : ℕ), (Tw.Floor e).Finite

section
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5} {d7 : I7 d6}
  {d8 : I8 d7}
structure Lifts (d9 : I9 d8) (E : LocalLiftingRing.Cf p) (r₀ r₁ : AbsGaloisRat → GL (Fin p) (LocalLiftingRing.OE E)) : Prop where
  fd : FiniteDimensional ℚ_[p] E
  l0 : IsLift (Data.sq (-(d2.q1 : ℚ))) (Data.sq (d2.l1 : ℚ)) d9.F r₀
  l1 : IsLift (Data.sq (-(d2.q1 : ℚ))) (Data.sq (d2.l1 : ℚ)) d9.F r₁
  i0 : AutomorphyLiftingStatement.Iso (Gal (d2.k ⊔ d9.F)) d8.r0 (LocalLiftingRing.push (toPadicAlgClosure E) r₀)
  i1 : ∃ h : p = d4.f.n, AutomorphyLiftingStatement.Iso (Gal (d2.k ⊔ d9.F)) (castRepDimension h d4.r) (LocalLiftingRing.push (toPadicAlgClosure E) r₁)
  s0 : SpansE (Gal (d2.k ⊔ d9.F)) r₀
  s1 : SpansE (Gal (d2.k ⊔ d9.F)) r₁
end
def LargeFieldPreliminary : Prop := AllData fun _ _ _ _ _ _ _ _ _ d8 => ∀ d9 : I9 d8, ∃ E r₀ r₁, Lifts d9 E r₀ r₁
def LargeFieldChoice : Prop := AllData fun p _ _ d2 d3 _ _ _ _ d8 => ∃ (d9 : I9 d8) (E : LocalLiftingRing.Cf p) (r₀ r₁ : AbsGaloisRat → GL (Fin p) (LocalLiftingRing.OE E))
  (V : Finset (Ideal Zb)), let δ := Data.sq (-(d2.q1 : ℚ)); let s := Data.sq (d2.l1 : ℚ)
  Lifts d9 E r₀ r₁ ∧ Ok δ s d9.F ∧ Places p δ s d9.F V ∧ (∀ P ∈ V, LieOverSamePlace d2.E P d3.P) ∧ UnrOff δ d9.F (fun P => (p : Zb) ∈ P) r₀ ∧
    UnrOff δ d9.F (fun P => (p : Zb) ∈ P) r₁ ∧
    ∀ P ∈ V, LocalLiftingRing.Large E (kF δ d9.F) P ∧ Connect (kF δ d9.F) P (LocalLiftingRing.push (toPadicIntegralClosure E) r₀) (LocalLiftingRing.push (toPadicIntegralClosure E) r₁)
def Claims : Prop := LemmaB1_3 ∧ AuxiliaryDataForAllPrimeSets ∧ (∀ d : I1, d.Claims) ∧ (∀ (d1 : I1) (d : I2 d1), d.Claims) ∧
  AllData fun _ _ _ _ _ d4 _ d6 d7 d8 => d4.Claims ∧ d6.Claims ∧ d7.Claims ∧ d8.Claims ∧ LargeExist d8 ∧ ∀ d9 : I9 d8, d9.Claims ∧ AxisExist d9 ∧
    ∀ d10 : AuxiliaryFieldDatum d9, PropB2_4 d9 d10 ∧ CExists d9

def OneLayerAnnihilationReduction : Prop := CharactersWithLocalConditions.Chebotarev → LemmaB1_1 → ObstructionCocycleExists → LiftOfCoboundaryDefect → LiftsDifferByCocycle → LocUnr → OneLayerAnnihilation
def RamificationRemovalReduction : Prop := AuxiliaryDataForAllPrimeSets → RamificationRemoval
def N_b61 : Prop := OneLayerAnnihilation → RamificationRemoval → PropB6_1
def N_setup : Prop := Claims → ProjFacts → LargeFieldChoice → B4_3 → PropB5_4 → LemmaB5_5 → PropB6_1 → LemmaB6_2 → SetupAll
def N_full : Prop := Claims → FullAll
def N_abs : Prop := CountAlg → ArtinGalois.UnitaryFormCount.AbsCount
end ArtinGalois.AutomorphyLiftingGlobalData
