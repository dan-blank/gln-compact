import Functoriality.SmallRank.AutomorphicForms.Definitions.AutomorphyTheorems
import Mathlib.GroupTheory.Transfer
open NumberField Matrix
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n l : ℕ} [Fact l.Prime]
def Plus (F k : Fld) : Prop := FiniteDimensional ℚ k ∧ (IsTotallyReal k ∨ IsCMField k) ∧
  ∀ a, a ∈ F ↔ a ∈ k ∧ ∀ φ : Qb →+* ℂ, (starRingEnd ℂ) (φ a) = φ a
def IsChr (H : Subgroup G) (μ : G → Ql l) : Prop := IsHom H μ ∧ μ 1 = 1 ∧ ContinuousOn μ H
def PolAt {A : Type} [Field A] (k : Fld) (r : Rep n A) (μ : G → A) (c : G) (e : A) : Prop :=
  (e = 1 ∨ e = -1) ∧ (IsCMField k → e = -μ c) ∧ ∃ J : Matrix (Fin n) (Fin n) A, Jᵀ = e • J ∧ J.det ≠ 0 ∧
    ∀ g ∈ Gal k, (r g).valᵀ * J * (r (c * g * c)).val = μ g • J
def IsPolarizedPair {A : Type} [Field A] (k : Fld) (r : Rep n A) (μ : G → A) : Prop := ∃ c e, IsCx c ∧ PolAt k r μ c e
def IsTotallyOddPolarized (k : Fld) (r : Rep n (Ql l)) (μ : G → Ql l) : Prop := ∀ c, IsCx c → PolAt k r μ c 1
def IsCyclotomicPowerModTwoUpToFinite (F : Fld) (μ : G → Ql l) (m : ℤ) : Prop := ∃ (a : ℤ) (N : Fld), FiniteDimensional ℚ N ∧
  ∀ g ∈ Gal F ⊓ Gal N, μ g = eps l g ^ (m + 2 * a)
section
variable {F k : Fld} [NumberField F] [NumberField k]
def IsNormPullback (χ : Hecke F) (χ' : Hecke k) : Prop := ∀ P hP (a : (ptk F P hP).Kˣ) (b : (ptk k P hP).Kˣ),
  (a : (ptk F P hP).K) = (ptk F P hP).nm (ptk k P hP) b → χ'.loc _ b = χ.loc _ a
def IsGaloisCharacterOfHecke (ι : Ql l ≃+* ℂ) (χ : Hecke F) (ν : G → Ql l) : Prop := IsChr (Gal F) ν ∧
  ∀ P hP, (l : Zb) ∉ P → ∀ w : (ptk F P hP).W, ι (ν w) = χ.loc _ (weilReciprocityMap (ptk F P hP) w)
def CuspRepIso (π π' : Cusp k (Fin n)) : Prop := ∃ e : π.1 ≃ₗ[ℂ] π'.1,
  ∀ g (φ ψ : π.1), ψ.1 = SymplecticTransfer.rt g φ.1 → (e ψ).1 = SymplecticTransfer.rt g (e φ).1
end
def FC.cc (π : FC n) : Cusp π.k (Fin n) :=
  if h : IsCMField π.k then π.π.cj (IsCMField.complexConj π.k).toRingEquiv else π.π
def IsConjugateDualPair (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) : Prop := Plus F π.k ∧
  (∀ v v', χ.re v (-1) = χ.re v' (-1)) ∧ ∃ χ', IsNormPullback χ χ' ∧ CuspRepIso π.cc (π.π.dual.tw χ')
def IsPolarizedPair₂ (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) : Prop := IsConjugateDualPair π F χ ∧ (IsCMField π.k →
  (∀ v, χ.re v (-1) = (-1) ^ n) ∧ ∃ a : ℤ, ∀ x, ‖(χ.χ x : ℂ)‖ = abI x ^ (2 * a))
structure IsGal0 (π : FC n) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) : Prop where
  rep : IsRep (Gal π.k) r
  ss : IsSemisimpleOn₂ (Gal π.k) (gen r)
  ne : ∀ P hP, (l : Zb) ∉ P → wdPar (π.pt P hP) ι (fun g => (gen r g).val) = π.normalizedTwistParameter P hP
  pure : ∃ w : ℤ, ∀ P hP, (l : Zb) ∉ P → ∀ a ∈ π.normalizedTwistParameter P hP, a.2 = -(w : ℝ) / 2
  dR : ∀ a, π.π.Wt a → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights n l π.k P r (htOf ι a)
  iw : ∀ P hP, (l : Zb) ∈ P → Fixes (π.loc P hP) (Iw _ n) → WDl ι (π.pt P hP) r (π.normalizedTwistParameter P hP) ∧
    PadicHodge.sst n l π.k P r ∧ ((π.loc P hP).Sph → PadicHodge.cris n l π.k P r)
def PolarizedGaloisRepExistenceWtDivFour : Prop := ∀ (n : ℕ) (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) (l : ℕ) [Fact l.Prime] ι,
  0 < n → π.π.IsRegularAlgebraic → IsPolarizedPair₂ π F χ → ∃ ρ ν, IsGaloisCharacterOfHecke ι χ ν ∧ IsGal0 π l ι ρ ∧
    IsTotallyOddPolarized π.k (gen ρ) fun g => eps l g ^ (1 - (n : ℤ)) * ν g
def IsShinRegular {K : Type} [Field K] (a : (K →+* ℂ) → Fin n → ℤ) : Prop := Odd n ∨
  (Even n ∧ ∃ τ, ∃ i j : Fin n, Even i.val ∧ j.val = i.val + 1 ∧ a τ j < a τ i)
def B2' : Prop := ∀ (n : ℕ) (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) (l : ℕ) [Fact l.Prime] ι a,
  0 < n → π.π.Wt a → IsShinRegular a → IsConjugateDualPair π F χ → ∃ ρ : Rep n (Ol l), IsRep (Gal π.k) ρ ∧
    IsSemisimpleOn₂ (Gal π.k) (gen ρ) ∧ ∀ P hP,
      ((l : Zb) ∉ P → wdPar (π.pt P hP) ι (fun g => (gen ρ g).val) = π.normalizedTwistParameter P hP) ∧
      ((l : Zb) ∈ P → WDl ι (π.pt P hP) ρ (π.normalizedTwistParameter P hP))
def PA (F : Fld) (π : FC n) (ι : Ql l ≃+* ℂ) (ρ : Rep n (Ol l)) (μ : G → Ql l) : Prop :=
  ∃ (_ : NumberField F) (χ : Hecke F) (ν : G → Ql l), π.π.IsRegularAlgebraic ∧ IsPolarizedPair₂ π F χ ∧ IsGaloisCharacterOfHecke ι χ ν ∧ IsGal0 π l ι ρ ∧
    ∀ g ∈ Gal F, μ g = eps l g ^ (1 - (n : ℤ)) * ν g
def IsAlgebraicGaloisRep (k : Fld) (R : Rep n (Ol l)) : Prop := UnrAE k (gen R) ∧
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ M, PadicHodge.deRhamWithHodgeTateWeights n l k P R M
def FC.LevelPotentiallyPrimeTo (π : FC n) (l : ℕ) : Prop := ∀ P hP, (l : Zb) ∈ P → ∃ k' fd, π.k ≤ k' ∧
  SymmetricPowerDeduction.Loc.Unr (resP (π.pt P hP) (ptP k' fd P hP) 1 (π.par P hP))
def IsResidualCharacter (F : Fld) (μ : G → Ql l) (μb : G → kl l) : Prop :=
  ∀ g ∈ Gal F, ∃ o : Ol l, (o : Ql l) = μ g ∧ IsLocalRing.residue _ o = μb g
end AutomorphicRepresentationsGL
