import Mathlib
import Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility
import ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs

set_option autoImplicit false

open scoped NumberField Polynomial Matrix Pointwise
open Polynomial NumberField IsDedekindDomain DworkFamily.St

noncomputable section
namespace ArtinGalois.Data

def sq (a : ℚ) : Qb := Classical.choose (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

def sqrtF (a : ℚ) : Fld := IntermediateField.adjoin ℚ {sq a}
def cubeRootTwoSplittingField : Fld := IntermediateField.adjoin ℚ {z : Qb | z ^ 3 = 2}
open Classical in
def quad (a : ℚ) (g : AbsGaloisRat) : ℤ := if g (sq a) = sq a then 1 else -1
def FinGal (F : Fld) : Prop := FiniteDimensional ℚ F ∧ IsGalois ℚ F
def TotReal (F : Fld) : Prop := ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ x ∈ F, c x = x
def IsTotallyComplexField (F : Fld) : Prop := ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∃ x ∈ F, c x ≠ x
def UnrIn (F : Fld) (l : ℕ) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, ∀ σ : AbsGaloisRat, ∀ x ∈ F, g (σ x) = σ x
def SplitIn (F : Fld) (l : ℕ) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ DecompositionGroupAt P, ∀ σ : AbsGaloisRat, ∀ x ∈ F, g (σ x) = σ x
def InertIn (F : Fld) (l : ℕ) : Prop := UnrIn F l ∧
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ σ : AbsGaloisRat, ∃ g ∈ DecompositionGroupAt P, ∀ x ∈ F, g x = σ x
def LinDisj (F F' : Fld) : Prop :=
  Module.finrank ℚ (F ⊔ F' : Fld) = Module.finrank ℚ F * Module.finrank ℚ F'
def LieOverSamePlace (F : Fld) (P P' : Ideal Zb) : Prop := P.under (𝓞 F) = P'.under (𝓞 F)
def Over (l : ℕ) (P : Ideal Zb) : Prop := P.IsMaximal ∧ (l : Zb) ∈ P

structure I1 where
  Q' : Fld
  fdQ : FiniteDimensional ℚ Q'
  real : TotReal Q'
  L : Fld
  fdL : FiniteDimensional ℚ L
  le : Q' ≤ L
  gal : ∀ g ∈ Gal Q', ∀ x ∈ L, g x ∈ L
  cube : cubeRootTwoSplittingField ≤ L

structure I2 (d1 : I1) where
  S : Finset ℕ
  prime_of_mem_S : ∀ l ∈ S, l.Prime
  q1 : ℕ
  q2 : ℕ
  l1 : ℕ
  l2 : ℕ
  prime : q1.Prime ∧ q2.Prime ∧ l1.Prime ∧ l2.Prime
  distinct : [q1, q2, l1, l2].Nodup
  unr : ∀ l ∈ [q1, q2, l1, l2], UnrIn d1.L l
  cong : ((q1 : ZMod (8 * S.prod id)) = -1) ∧ ((q2 : ZMod (8 * S.prod id)) = -1) ∧
    ((l1 : ZMod (8 * S.prod id)) = 1) ∧ ((l2 : ZMod (8 * S.prod id)) = 1)
namespace I2
variable {d1 : I1} (d : I2 d1)
def E : Fld := sqrtF (-(d.q1 : ℚ))
def k : Fld := d.E ⊔ sqrtF (-(d.q2 : ℚ)) ⊔ sqrtF ((d.l1 : ℚ) * d.l2)
def k' : Fld := d.k ⊔ sqrtF (d.l1 : ℚ)
def kp : Fld := sqrtF ((d.q1 : ℚ) * d.q2) ⊔ sqrtF ((d.l1 : ℚ) * d.l2)
def ω (g : AbsGaloisRat) : ℤ := quad (d.l1 : ℚ) g
instance (a : ℚ) : FiniteDimensional ℚ (sqrtF a) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) (sq a))
instance fdE : FiniteDimensional ℚ d.E := by unfold I2.E; infer_instance
instance fdk : FiniteDimensional ℚ d.k := by unfold I2.k; infer_instance
instance fdk' : FiniteDimensional ℚ d.k' := by unfold I2.k'; infer_instance
instance finiteDimensional_kp : FiniteDimensional ℚ d.kp := by unfold I2.kp; infer_instance
instance : NumberField d.E := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
instance : NumberField d.k := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
instance : NumberField d.k' := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
instance : NumberField d.kp := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
end I2

section p
variable (p : ℕ) [Fact p.Prime]
structure I3 (d1 : I1) (d2 : I2 d1) where
  b : ℕ
  hb : p = 2 * b + 1
  ge7 : 7 ≤ p
  unr : UnrIn (d1.L ⊔ d2.k') p
  cop : Nat.Coprime p (Module.finrank ℚ d1.L)
  split : SplitIn (d2.E ⊔ sqrtF (-(d2.q2 : ℚ))) p
  inert : InertIn (sqrtF ((d2.l1 : ℚ) * d2.l2)) p
  ι : Ql p ≃+* ℂ
  j : Qb →+* Ql p
  P : Ideal Zb
  hP : Ind j P
  v0 : Ideal Zb
  v1 : Ideal Zb
  o0 : Over p v0
  o1 : Over p v1
  e0 : LieOverSamePlace d2.E v0 P
  e1 : LieOverSamePlace d2.E v1 P
  ne : ¬ LieOverSamePlace d2.k v0 v1
  deg0 : qN d2.k v0 = p ^ 2
  deg1 : qN d2.k v1 = p ^ 2
variable {p} {d1 : I1} {d2 : I2 d1}
def I3.residualCharpoly (d : I3 p d1 d2) (g : AbsGaloisRat) : (Ql p)[X] := (X - 1) ^ (d.b + 1) * (X - C ((d2.ω g : ℤ) : Ql p)) ^ d.b
end p

section rep
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def stepWeights (b κ : ℕ) : Multiset ℤ := (Finset.Icc (-(b : ℤ)) b).val.map (· * (κ : ℤ))
def HasStepHodgeTateWeights (F : Fld) (b κ : ℕ) (r : Rep p n) : Prop := ∀ P, Over p P → ∀ j' : Qb →+* Ql p, Ind j' P →
  IsDeRhamLocalRep (localGaloisSubgroup j' F P) (pullbackToLocalGalois j' r) ∧ ∀ γ : Γ p, HasHodgeTateWeightMultiset (localGaloisSubgroup j' F P) (pullbackToLocalGalois j' r) γ (stepWeights b κ)
def RedIs (F : Fld) (r : Rep p n) (Q : AbsGaloisRat → (Ql p)[X]) : Prop := ∀ g ∈ Gal F, ∀ i,
  ‖(r g).val.charpoly.coeff i‖ ≤ 1 ∧ ‖((r g).val.charpoly - Q g).coeff i‖ < 1
def Slopes (H : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p n) (s : Multiset ℝ) : Prop :=
  ∃ r N, PadicHodge.IsWeilDeligneRepOf H U r N ∧ ∀ γ ∈ H, ∀ f : ℕ, 0 < f → PadicHodge.Deg γ 0 f →
    s = ((r γ).charpoly.roots).map fun α => Real.logb p ‖α‖ / f
def exteriorPowerMatrix₂ (i : ℕ) {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix {I : Finset (Fin n) // I.card = i} {I : Finset (Fin n) // I.card = i} R :=
  fun I J => (A.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det
open Classical in
def TwistedExteriorPower (κ i : ℕ) (U : LocalGaloisMatrixFunction p n) : LocalGaloisMatrixFunction p (Fintype.card {I : Finset (Fin n) // I.card = i}) := fun g =>
  let M := ((localCyclotomicCharacter g : PadicAlgClosure p) ^ (κ * i * (n - i) / 2)) • (exteriorPowerMatrix₂ i (U g).val).submatrix
    (Fintype.equivFin _).symm (Fintype.equivFin _).symm
  if h : IsUnit M then h.unit else 1
def Break (H : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p n) (κ i : ℕ) : Prop :=
  0 < i ∧ i < n ∧ ∃ s, Slopes H (TwistedExteriorPower κ i U) s ∧ (0 : ℝ) ∈ s
end rep

section four
variable {p : ℕ} [Fact p.Prime]
structure Linked (k k' : Fld) [NumberField k] [IsCMField k] (ι : Ql p ≃+* ℂ) (b κ : ℕ) (Q : AbsGaloisRat → (Ql p)[X])
    (v0 v1 : Ideal Zb) (f : RamanujanSelberg.Form k) (r : Rep p f.n) : Prop where
  pol : ArtinGalois.Aut.Polarised f
  rank : f.n = 2 * b + 1
  step : ArtinGalois.Aut.Step (κ : ℤ) f
  bel : ArtinGalois.Aut.Belongs ι f r
  red : RedIs k r Q
  nomon : ∀ v : RamanujanSelberg.Pl k, ArtinGalois.Aut.NoMon v f.φ
  unr0 : ∀ v : RamanujanSelberg.Pl k, v.asIdeal = v0.under (𝓞 k) → ArtinGalois.Aut.Unr v f.φ
  break_iff_eq_one : ∀ j' : Qb →+* Ql p, Ind j' v0 → ∀ i, Break (localGaloisSubgroup j' k v0) (pullbackToLocalGalois j' r) κ i ↔ i = 1
  sc1 : ∀ v : RamanujanSelberg.Pl k, v.asIdeal = v1.under (𝓞 k) → ArtinGalois.Aut.IsSupercuspidalAt v f.φ
  sc2 : ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∉ P ∧ (∀ g ∈ DecompositionGroupAt P ⊓ Gal k, ∀ x ∈ k', g x = x) ∧
    ∀ v : RamanujanSelberg.Pl k, v.asIdeal = P.under (𝓞 k) → ArtinGalois.Aut.IsSupercuspidalAt v f.φ
variable {d1 : I1} {d2 : I2 d1}
structure I4 (d3 : I3 p d1 d2) where
  κ : ℕ
  pos : 0 < κ
  dvd : p ^ 2 - 1 ∣ κ
  cm : IsCMField d2.k
  f : RamanujanSelberg.Form d2.k
  r : Rep p f.n
  linked : haveI := cm; Linked d2.k d2.k' d3.ι d3.b κ d3.residualCharpoly d3.v0 d3.v1 f r
end four

section five
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2}
structure I5 (d4 : I4 d3) where
  T : Finset ℕ
  T' : Finset ℕ
  prime : ∀ l ∈ T ∪ T', l.Prime
  pT : p ∉ T
  unrT : ∀ l ∈ T, UnrIn (d1.L ⊔ d2.k') l
  unrπ : ∀ l ∈ T, ∀ v : RamanujanSelberg.Pl d2.k, (l : 𝓞 d2.k) ∈ v.asIdeal → ArtinGalois.Aut.Unr v d4.f.φ
def New (p : ℕ) (T T' : Finset ℕ) (Fs : Fld) (l : ℕ) : Prop :=
  l.Prime ∧ l ∉ T ∧ l ∉ T' ∧ UnrIn (Fs ⊔ cyc p) l
def CycStep (F F' : Fld) : Prop :=
  F ≤ F' ∧ FiniteDimensional ℚ F' ∧ TotReal F ∧ TotReal F' ∧
  (∃ l, l.Prime ∧ Module.finrank ℚ F' = l * Module.finrank ℚ F) ∧ (∀ g ∈ Gal F, ∀ x ∈ F', g x ∈ F') ∧
  ∃ σ ∈ Gal F, ∀ g ∈ Gal F, ∃ m : ℕ, ∀ x ∈ F', g x = (σ ^ m) x
def Step (p : ℕ) (T T' : Finset ℕ) (Fs F F' : Fld) : Prop :=
  CycStep F F' ∧ (∀ l ∈ T, ∀ P, Over l P → ∀ g ∈ DecompositionGroupAt P ⊓ Gal F, ∀ x ∈ F', g x = x) ∧
  ∃ l, New p T T' Fs l ∧ ∃ P, Over l P ∧ ∃ g ∈ Ine P ⊓ Gal F, ∃ x ∈ F', g x ≠ x
def Tower (p : ℕ) (T T' : Finset ℕ) (Fs F0 : Fld) (m : ℕ) (t : ℕ → Fld) : Prop :=
  t 0 = F0 ∧ ∀ i < m, Step p T T' (Fs ⊔ t i) (t i) (t (i + 1))
def LocChar (l : ℕ) (F : Fld) (P : Ideal Zb) (χ : AbsGaloisRat → ZMod l) : Prop :=
  (∀ a ∈ DecompositionGroupAt P ⊓ Gal F, ∀ b ∈ DecompositionGroupAt P ⊓ Gal F, χ (a * b) = χ a + χ b) ∧
  ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ DecompositionGroupAt P ⊓ Gal F, ∀ h ∈ DecompositionGroupAt P ⊓ Gal F ⊓ Gal F1, χ (a * h) = χ a
def LemmaB2_1 (p : ℕ) (T T' : Finset ℕ) (Fs : Fld) : Prop := FiniteDimensional ℚ Fs → ∀ F0 : Fld, FiniteDimensional ℚ F0 → TotReal F0 →
  ∀ (Z : Finset (Ideal Zb)), (∀ P ∈ Z, P.IsMaximal ∧ ∀ l ∈ T, (l : Zb) ∉ P) →
  (∀ P ∈ Z, ∀ P' ∈ Z, LieOverSamePlace F0 P P' → P = P') →
  (∀ (l : ℕ), l.Prime → ∀ χ : Ideal Zb → AbsGaloisRat → ZMod l, (∀ P ∈ Z, LocChar l F0 P (χ P)) →
    ∃ (F' : Fld) (ψ : AbsGaloisRat → ZMod l), Step p T T' (Fs ⊔ F0) F0 F' ∧ Module.finrank ℚ F' = l * Module.finrank ℚ F0 ∧
      (∀ a ∈ Gal F0, ∀ b ∈ Gal F0, ψ (a * b) = ψ a + ψ b) ∧ (∀ g ∈ Gal F0, ψ g = 0 ↔ g ∈ Gal F') ∧
      ∀ P ∈ Z, ∀ g ∈ DecompositionGroupAt P ⊓ Gal F0, ψ g = χ P g) ∧
  ∀ H : Ideal Zb → Subgroup AbsGaloisRat, (∀ P ∈ Z, H P ≤ DecompositionGroupAt P ⊓ Gal F0 ∧
      (∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ DecompositionGroupAt P ⊓ Gal F1 ≤ H P) ∧
      ∀ g ∈ DecompositionGroupAt P ⊓ Gal F0, ∀ h ∈ H P, g * h * g⁻¹ ∈ H P) →
    ∃ (m : ℕ) (t : ℕ → Fld), Tower p T T' Fs F0 m t ∧
      ∀ P ∈ Z, ∀ σ ∈ Gal F0, ∀ g ∈ DecompositionGroupAt (σ • P) ⊓ Gal (t m), σ⁻¹ * g * σ ∈ H P
end five

section six
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3}
structure I6 (d5 : I5 d4) where
  l6 : ℕ
  new : New p d5.T d5.T' (d1.L ⊔ d2.k') l6
  split : SplitIn (d2.k' ⊔ cyc p) l6
  c : AbsGaloisRat → ZMod p
  cocyc : ∀ a ∈ Gal d2.kp, ∀ b ∈ Gal d2.kp, c (a * b) = c a + (d2.ω a : ZMod p) * c b
  cont : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal d2.kp, ∀ h ∈ Gal F1, c (a * h) = c a
  triv : ∀ l, (l ∈ d5.T ∨ l = p) → ∀ P, Over l P → ∃ m : ZMod p, ∀ g ∈ DecompositionGroupAt P ⊓ Gal d2.kp,
    c g = (d2.ω g : ZMod p) * m - m
  ram : ∃ P, Over l6 P ∧ ¬ ∃ m : ZMod p, ∀ g ∈ Ine P ⊓ Gal d2.kp, c g = (d2.ω g : ZMod p) * m - m
  onto : ∀ (a : ZMod p) (e : ℤ), (e = 1 ∨ e = -1) → ∃ g ∈ Gal d2.kp, c g = a ∧ d2.ω g = e
  Mt : Fld
  hMt : ∀ g, g ∈ Gal Mt ↔ g ∈ Gal d2.kp ∧ c g = 0 ∧ d2.ω g = 1
  M : Fld
  hM : ∀ g, g ∈ Gal M ↔ g ∈ Gal d2.kp ∧ c g = 0
structure I7 {d5 : I5 d4} (d6 : I6 d5) where
  n0 : ℕ
  n0p : n0.Prime
  p_lt_n0 : p < n0
  s2 : Fld
  s3 : Fld
  st2 : Step p d5.T d5.T' (d1.L ⊔ d2.k' ⊔ d6.Mt) d2.kp s2
  st3 : Step p d5.T d5.T' (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ s2) d2.kp s3
  deg2 : Module.finrank ℚ s2 = 2 * Module.finrank ℚ d2.kp
  deg3 : Module.finrank ℚ s3 = n0 * Module.finrank ℚ d2.kp
  split2 : ∀ P, Over p P → ∀ g ∈ DecompositionGroupAt P ⊓ Gal d2.kp, ∀ x ∈ s2, g x = x
  inert3 : ∀ P, Over p P → ∀ σ ∈ Gal d2.kp, ∃ g ∈ DecompositionGroupAt P ⊓ Gal d2.kp, ∀ x ∈ s3, g x = σ x
  unr3 : ∀ P, Over p P → ∀ g ∈ Ine P ⊓ Gal d2.kp, ∀ x ∈ s3, g x = x
  fv : Ideal Zb
  hfv : Over p fv ∧ LieOverSamePlace d2.k fv d3.v0
namespace I7
variable {d5 : I5 d4} {d6 : I6 d5} (d : I7 d6)
def frakKPlus : Fld := d.s2 ⊔ d.s3
def kk : Fld := d2.k ⊔ d.frakKPlus
def frakKCompositumM : Fld := d.kk ⊔ d6.M
end I7

open Classical in
def IndRep {N : ℕ} (s : Fin N → AbsGaloisRat) (Mf : Fld) (ψ : Rep p 1) : Rep p N := fun g =>
  let A : Matrix (Fin N) (Fin N) (Ql p) := fun a b => if (s a)⁻¹ * g * s b ∈ Gal Mf then (ψ ((s a)⁻¹ * g * s b)).val 0 0 else 0
  if h : IsUnit A then h.unit else 1
def Cosets {N : ℕ} (kf Mf : Fld) (s : Fin N → AbsGaloisRat) : Prop :=
  (∀ a, s a ∈ Gal kf) ∧ (∀ a b, (s a)⁻¹ * s b ∈ Gal Mf → a = b) ∧ ∀ g ∈ Gal kf, ∃ a, (s a)⁻¹ * g ∈ Gal Mf
def IsCharacterWithWeights (E Mf : Fld) (j : Qb →+* Ql p) (w : (Qb →+* Ql p) → ℤ) (ψ : Rep p 1) : Prop :=
  IsRep Mf ψ ∧ (∀ g ∈ Gal Mf, ‖(ψ g).val 0 0 - 1‖ < 1) ∧
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal Mf, ψ g = 1) ∧
  (∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ g ∈ Gal Mf, ψ (c * g * c) = (ψ g)⁻¹) ∧
  ∀ P, Over p P → ∀ j' : Qb →+* Ql p, Ind j' P → (∀ x ∈ E, j' x = j x) →
    ∃ F' : Fld, Mf ≤ F' ∧ FiniteDimensional ℚ F' ∧
      Nat.Coprime ((Ine P ⊓ Gal F').relIndex (Ine P ⊓ Gal Mf)) p ∧
      IsCrystallineRep (localGaloisSubgroup j' F' P) (pullbackToLocalGalois j' ψ) ∧
      ∀ γ : Γ p, HasHodgeTateWeightMultiset (localGaloisSubgroup j' Mf P) (pullbackToLocalGalois j' ψ) γ {-(w ((γ : Ql p →+* Ql p).comp j'))}
structure I8 {d5 : I5 d4} {d6 : I6 d5} (d7 : I7 d6) where
  w : (Qb →+* Ql p) → ℤ
  weightEqOfRestrictEq : ∀ σ σ' : Qb →+* Ql p, (∀ x ∈ d7.frakKCompositumM, σ x = σ' x) → w σ = w σ'
  s : Fin p → AbsGaloisRat
  cos : Cosets d7.kk d7.frakKCompositumM s
  dist : ∀ u, Over p u → (LieOverSamePlace d2.k u d3.v0 ∨ LieOverSamePlace d2.k u d3.v1) → ∀ τ : Qb →+* Ql p, Ind τ u →
    (Finset.univ.val.map fun a => w (τ.comp (s a : Qb →+* Qb))) = stepWeights d3.b d4.κ
  small : ∀ u, Over p u → LieOverSamePlace d2.k u d3.v0 → ∃ Pv : Ideal Zb, Over p Pv ∧ LieOverSamePlace d7.kk Pv u ∧
    (∀ σ : Qb →+* Ql p, ∀ P, Ind σ P → LieOverSamePlace d7.frakKCompositumM P Pv → w σ = -(d3.b * d4.κ : ℤ))
  large : ∀ u, Over p u → (LieOverSamePlace d2.k u d3.v0 ∨ LieOverSamePlace d2.k u d3.v1) → ∀ I : Finset (Fin p),
    (LieOverSamePlace d2.k u d3.v0 → 1 < I.card) → 0 < I.card → I.card < p →
    ∃ τ : Qb →+* Ql p, Ind τ u ∧ ∃ a ∈ I, ∃ a' ∉ I, w (τ.comp (s a' : Qb →+* Qb)) < w (τ.comp (s a : Qb →+* Qb))
  Pv : Ideal Zb
  hPv : Over p Pv ∧ LieOverSamePlace d7.kk Pv d7.fv ∧
    ∀ σ : Qb →+* Ql p, ∀ P, Ind σ P → LieOverSamePlace d7.frakKCompositumM P Pv → w σ = -(d3.b * d4.κ : ℤ)
  ψ : Rep p 1
  hψ : IsCharacterWithWeights d2.E d7.frakKCompositumM d3.j w ψ
end six

section nine
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6}
def Kf (d7 : I7 d6) (F : Fld) : Fld := d1.L ⊔ d2.k ⊔ F ⊔ cyc p
def Large (d8 : I8 d7) (F : Fld) : Prop :=
  (∀ P : Ideal Zb, P.IsMaximal → ∀ g ∈ Ine P ⊓ Gal F, ∀ x ∈ Kf d7 F ⊔ d6.Mt, g x = x) ∧
  (∀ P, Over p P → ∀ g ∈ DecompositionGroupAt P ⊓ Gal F, ∀ x ∈ Kf d7 F ⊔ d6.Mt, g x = x) ∧
  (∀ P, Over p P → ∀ j' : Qb →+* Ql p, Ind j' P → ∀ a : Fin p,
    IsCrystallineRep (localGaloisSubgroup j' (d2.k ⊔ F) P) (pullbackToLocalGalois j' fun h => d8.ψ ((d8.s a)⁻¹ * h * d8.s a)) ∧
    ∀ g ∈ DecompositionGroupAt P ⊓ Gal (d2.k ⊔ F), ∀ m : ℕ, 0 < m → d8.ψ ((d8.s a)⁻¹ * g * d8.s a) ^ m = 1 →
      d8.ψ ((d8.s a)⁻¹ * g * d8.s a) = 1) ∧
  ∀ P, Over p P → ∀ z : Qb, z ^ (qN d7.kk P - 1) = -(p : Qb) → ∀ g ∈ DecompositionGroupAt P ⊓ Gal (d2.k ⊔ F), g z = z
structure I9 (d8 : I8 d7) where
  m : ℕ
  t : ℕ → Fld
  tower : Tower p d5.T d5.T' (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk) (d7.frakKPlus ⊔ d1.Q') m t
  large : Large d8 (t m)
namespace I9
variable {d8 : I8 d7} (d : I9 d8)
def F : Fld := d.t d.m
def K : Fld := Kf d7 d.F
def IsAdaptedConjugation (c : AbsGaloisRat) : Prop := c ∈ Gal d.F ∧ (∀ x ∈ d1.L ⊔ d.F ⊔ d6.M, c x = x) ∧
  (∃ c', RegularReciprocity.St.IsComplexConjugationElement c' ∧ ∀ x ∈ d2.k ⊔ cyc p, c x = c' x) ∧ d2.ω c = -1
end I9
def CycExt (e : ℕ) (F' F'' : Fld) : Prop := F' ≤ F'' ∧ FiniteDimensional ℚ F'' ∧
  Module.finrank ℚ F'' = e * Module.finrank ℚ F' ∧ (∀ g ∈ Gal F', ∀ x ∈ F'', g x ∈ F'') ∧
  ∃ σ ∈ Gal F', ∀ g ∈ Gal F', ∃ m : ℕ, ∀ x ∈ F'', g x = (σ ^ m) x
def OmegaP (F KM Ω : Fld) : Prop :=
  F ≤ Ω ∧ (∀ g ∈ Gal F, ∀ x ∈ Ω, g x ∈ Ω) ∧ TotReal Ω ∧
  (∀ F1 : Fld, F ≤ F1 → F1 ≤ Ω → FiniteDimensional ℚ F1 → (∀ g ∈ Gal F, ∀ x ∈ F1, g x ∈ F1) →
    ∃ m, (derivedSeries (Gal F) m).map (Gal F).subtype ≤ Gal F1) ∧
  Ω ⊓ KM = F ∧
  ∀ F' : Fld, F ≤ F' → F' ≤ Ω → FiniteDimensional ℚ F' →
    (∀ F'', CycExt p F' F'' → F'' ≤ Ω) ∧
    ∀ l, l.Prime → ∀ (Z : Finset (Ideal Zb)) (χ : Ideal Zb → AbsGaloisRat → ZMod l), (∀ P ∈ Z, P.IsMaximal ∧ LocChar l F' P (χ P)) →
      (∀ P ∈ Z, ∀ P' ∈ Z, LieOverSamePlace F' P P' → P = P') →
      ∃ ψ : AbsGaloisRat → ZMod l, (∀ a ∈ Gal F', ∀ b ∈ Gal F', ψ (a * b) = ψ a + ψ b) ∧
        (∃ F1 : Fld, F' ≤ F1 ∧ F1 ≤ Ω ∧ FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal F', ∀ h ∈ Gal F1, ψ (a * h) = ψ a) ∧
        (∃ g ∈ Gal F', ψ g ≠ 0) ∧ ∀ P ∈ Z, ∀ g ∈ DecompositionGroupAt P ⊓ Gal F', ψ g = χ P g
structure AuxiliaryFieldDatum {d8 : I8 d7} (d9 : I9 d8) where
  Ω : Fld
  hΩ : OmegaP (p := p) d9.F (d9.K ⊔ d6.Mt) Ω
def Ground (F Ω F' : Fld) : Prop := ∃ (m : ℕ) (t : ℕ → Fld), t 0 = F ∧ t m = F' ∧
  ∀ i < m, t (i + 1) ≤ Ω ∧ ∃ e, CycExt e (t i) (t (i + 1))

end nine

section axis
variable {p : ℕ} [Fact p.Prime]
structure IsAbelianProPQuotient₂ (G Gv : Fld) (c : AbsGaloisRat) (Pv : Ideal Zb) (d : ℕ) (a : AbsGaloisRat → Fin d → ℤ_[p]) : Prop where
  hom : ∀ x ∈ Gal G, ∀ y ∈ Gal G, a (x * y) = a x + a y
  cont : ContinuousOn a (Gal G)
  inv : ∀ h ∈ Gal G, a (c * h * c⁻¹) = -a h
  ram : ∀ P : Ideal Zb, P.IsMaximal → ¬ LieOverSamePlace Gv P Pv → ¬ LieOverSamePlace Gv P (c • Pv) → ∀ h ∈ Ine P ⊓ Gal G, a h = 0
  onto : ∀ y, ∃ h ∈ Gal G, a h = y
  univ : ∀ lam : AbsGaloisRat → ℤ_[p], (∀ x ∈ Gal G, ∀ y ∈ Gal G, lam (x * y) = lam x + lam y) → ContinuousOn lam (Gal G) →
    (∀ h ∈ Gal G, lam (c * h * c⁻¹) = -lam h) →
    (∀ P : Ideal Zb, P.IsMaximal → ¬ LieOverSamePlace Gv P Pv → ¬ LieOverSamePlace Gv P (c • Pv) → ∀ h ∈ Ine P ⊓ Gal G, lam h = 0) →
    ∃! ℓ : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p], ∀ h ∈ Gal G, lam h = ℓ (a h)
def Good (K : Fld) (c g : AbsGaloisRat) : Prop := g ∈ Gal K ∧ ∃ lam : AbsGaloisRat → ℤ_[p], (∀ x ∈ Gal K, ∀ y ∈ Gal K, lam (x * y) = lam x + lam y) ∧
  ContinuousOn lam (Gal K) ∧ (∀ h ∈ Gal K, lam (c * h * c⁻¹) = -lam h) ∧ lam g ≠ 0
def Refl (F KΩ : Fld) (ω : AbsGaloisRat → ℤ) (g : AbsGaloisRat) : Prop := g ∈ Gal F ∧ g ∈ Gal KΩ ∧ ω g = -1
def General (E : Fld) (g : AbsGaloisRat) : Prop := ∀ lam : AbsGaloisRat → ℤ_[p], (∀ x ∈ Gal E, ∀ y ∈ Gal E, lam (x * y) = lam x + lam y) →
  ContinuousOn lam (Gal E) → (∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ h ∈ Gal E, lam (c * h * c⁻¹) = -lam h) → (∃ h ∈ Gal E, lam h ≠ 0) →
  lam g ≠ 0
end axis

section eleven
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}
structure ReflectionTowerDatum {d9 : I9 d8} (d10 : AuxiliaryFieldDatum d9) where
  gs : Finset AbsGaloisRat
  refl : ∀ g ∈ gs, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω g ∧ General (p := p) d2.E g
  Fn : ℕ → Fld
  fin : ∀ n, FiniteDimensional ℚ (Fn n) ∧ d9.F ≤ Fn n ∧ ∀ g ∈ Gal d9.F, ∀ x ∈ Fn n, g x ∈ Fn n
  mono : Monotone Fn
  exh : ∀ x : Qb, ∃ n, x ∈ Fn n
  big : ∀ n, d9.K ⊔ sqrtF (d2.l1 : ℚ) ⊔ cyc (p ^ n) ≤ Fn n
  q : AbsGaloisRat → ℕ → Ideal Zb
  frob : ∀ g ∈ gs, ∀ n, (q g n).IsMaximal ∧ (p : Zb) ∉ q g n ∧
    ∀ f, IsFrob d9.F (q g n) f → ∀ x ∈ Fn n, f⁻¹ x = g x
  dist : ∀ g ∈ gs, ∀ g' ∈ gs, ∀ n n', LieOverSamePlace d9.F (q g n) (q g' n') → g = g' ∧ n = n'
namespace ReflectionTowerDatum
variable {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} (d : ReflectionTowerDatum d10)
def R : Set (ℕ → Ideal Zb) := (fun g => d.q g) '' d.gs
end ReflectionTowerDatum

def LamExists (d9 : I9 d8) : Prop := ∀ c, d9.IsAdaptedConjugation c → ∀ c', RegularReciprocity.St.IsComplexConjugationElement c' → ∃ lam : AbsGaloisRat → ℚ_[p],
  (∀ x ∈ Gal d9.K, ∀ y ∈ Gal d9.K, lam (x * y) = lam x + lam y) ∧ ContinuousOn lam (Gal d9.K) ∧
  (∀ h ∈ Gal d9.K, lam (c * h * c⁻¹) = -lam h) ∧ (∀ h ∈ Gal d9.K, lam (c' * h * c'⁻¹) = lam h) ∧ ∃ h ∈ Gal d9.K, lam h ≠ 0
end eleven

section lemmas
abbrev PlaceOfAlgebraicClosure : Type := Ideal Zb ⊕ (Qb →+* ℂ)
def ccOf (φ : Qb →+* ℂ) : AbsGaloisRat := Classical.epsilon fun c : AbsGaloisRat => ∀ z, φ (c z) = star (φ z)
def DecompositionGroupAt₂ (F : Fld) : PlaceOfAlgebraicClosure → Subgroup AbsGaloisRat
  | .inl P => DecompositionGroupAt P ⊓ Gal F
  | .inr φ => Subgroup.zpowers (ccOf φ) ⊓ Gal F
def IsSamePlace (F : Fld) : PlaceOfAlgebraicClosure → PlaceOfAlgebraicClosure → Prop
  | .inl P, .inl P' => LieOverSamePlace F P P'
  | .inr φ, .inr φ' => (∀ x ∈ F, φ x = φ' x) ∨ ∀ x ∈ F, φ x = star (φ' x)
  | _, _ => False
variable {l d : ℕ}
def IsContinuousOneCocycle (ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l)) (D : Subgroup AbsGaloisRat) (c : AbsGaloisRat → Fin d → ZMod l) : Prop :=
  (∀ a ∈ D, ∀ b ∈ D, c (a * b) = c a + ρ a *ᵥ c b) ∧
  ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ D, ∀ h ∈ D ⊓ Gal F1, c (a * h) = c a
def Coh (ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l)) (D : Subgroup AbsGaloisRat) (c c' : AbsGaloisRat → Fin d → ZMod l) : Prop :=
  ∃ m, ∀ a ∈ D, c a - c' a = ρ a *ᵥ m - m
def IsContinuousTwoCocycle (ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l)) (F : Fld) (z : AbsGaloisRat → AbsGaloisRat → Fin d → ZMod l) : Prop :=
  (∀ a ∈ Gal F, ∀ b ∈ Gal F, ∀ e ∈ Gal F, ρ a *ᵥ z b e - z (a * b) e + z a (b * e) - z a b = 0) ∧
  ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal F, ∀ b ∈ Gal F, ∀ h ∈ Gal F1, ∀ h' ∈ Gal F1, z (a * h) (b * h') = z a b
def IsContinuousTwoCoboundary (ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l)) (D : Subgroup AbsGaloisRat) (z : AbsGaloisRat → AbsGaloisRat → Fin d → ZMod l) : Prop :=
  ∃ y : AbsGaloisRat → Fin d → ZMod l, (∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ D, ∀ h ∈ D ⊓ Gal F1, y (a * h) = y a) ∧
    ∀ a ∈ D, ∀ b ∈ D, z a b = ρ a *ᵥ y b - y (a * b) + y a
def LemmaB1_1 : Prop := ∀ (F : Fld), FiniteDimensional ℚ F → ∀ (l : ℕ), l.Prime → ∀ (d : ℕ)
  (ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l)),
  (∀ a ∈ Gal F, ∀ b ∈ Gal F, ρ (a * b) = ρ a * ρ b) → (∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ h ∈ Gal F1 ⊓ Gal F, ρ h = 1) →
  Nat.Coprime (Nat.card (ρ '' (Gal F : Set AbsGaloisRat))) l →
  (∀ (Z : Finset PlaceOfAlgebraicClosure) (cv : PlaceOfAlgebraicClosure → AbsGaloisRat → Fin d → ZMod l), (∀ v ∈ Z, (∀ P, v = .inl P → P.IsMaximal)) → (∀ v ∈ Z, ∀ v' ∈ Z, IsSamePlace F v v' → v = v') →
    (∀ v ∈ Z, IsContinuousOneCocycle ρ (DecompositionGroupAt₂ F v) (cv v)) →
    ∃ c, IsContinuousOneCocycle ρ (Gal F) c ∧ ∀ v ∈ Z, Coh ρ (DecompositionGroupAt₂ F v) c (cv v)) ∧
  ∀ z, IsContinuousTwoCocycle ρ F z → (∀ v : PlaceOfAlgebraicClosure, (∀ P, v = .inl P → P.IsMaximal) → IsContinuousTwoCoboundary ρ (DecompositionGroupAt₂ F v) z) →
    IsContinuousTwoCoboundary ρ (Gal F) z
variable {p n : ℕ} [Fact p.Prime]
def UnrQuot (H : Subgroup (Γ p)) (W : LocalGaloisMatrixFunction p n) : ℕ :=
  sSup {e | ∃ V : Submodule (PadicAlgClosure p) (Fin n → PadicAlgClosure p), (∀ g ∈ H, ∀ v ∈ V, (W g).val *ᵥ v ∈ V) ∧
    (∀ g ∈ H, PadicHodge.Deg g 0 0 → ∀ x, (W g).val *ᵥ x - x ∈ V) ∧ Module.finrank (PadicAlgClosure p) ((Fin n → PadicAlgClosure p) ⧸ V) = e}
def LemmaB1_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (H : Subgroup (Γ p)) (W : LocalGaloisMatrixFunction p n), IsCrystallineRep H W →
  (∀ γ M, HasHodgeTateWeightMultiset H W γ M → ∀ m ∈ M, m ≤ 0) → (∃ s, Slopes H W s) →
  ∀ s, Slopes H W s → (∀ x ∈ s, 0 ≤ x) ∧ s.count 0 = UnrQuot H W
end lemmas

section claims
variable {p : ℕ} [Fact p.Prime] {d1 : I1}
def I3.Infinite (d2 : I2 d1) : Prop := ∀ M : ℕ, ∃ p > M, p.Prime ∧ 7 ≤ p ∧ UnrIn (d1.L ⊔ d2.k') p ∧
  Nat.Coprime p (Module.finrank ℚ d1.L) ∧ SplitIn (d2.E ⊔ sqrtF (-(d2.q2 : ℚ))) p ∧ InertIn (sqrtF ((d2.l1 : ℚ) * d2.l2)) p
end claims

end ArtinGalois.Data
