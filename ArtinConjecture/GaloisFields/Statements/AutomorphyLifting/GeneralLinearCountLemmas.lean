import ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
set_option autoImplicit false
open NumberField ArtinGalois.Data ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ Datum Frame Hyp IsUnramifiedTwist)
open UnitaryBaseChange (HighestWeightDatum)
noncomputable section
open scoped Classical
namespace ArtinGalois.GL

def ConductorExponentLe {k : CharactersWithLocalConditions.Fld} [NumberField k] {N : ℕ} {w : AdelicSymplecticBasics.Pl k} (e₀ : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)) : Prop :=
  ∃ y : ρ.Y, y ≠ 0 ∧ ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), (∀ i j : Fin N, i.val + 1 = N →
    ‖g.val i j - if j = i then 1 else 0‖ ≤ ‖((SymplecticTransfer.unif w : (AdelicSymplecticBasics.Fv k w)ˣ) : AdelicSymplecticBasics.Fv k w)‖ ^ e₀) → ρ.π g y = y

section
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} (d3 : I3 p d1 d2) [IsCMField d2.k]
def Ok (κ : ℕ) (Sf : Finset (RamanujanSelberg.Pl d2.k)) (f₀ : RamanujanSelberg.Form d2.k) (w₀ w₁ : RamanujanSelberg.Pl d2.k) (e₀ : ℕ)
    (B : Type) [DivisionRing B] [Algebra d2.k B] [StarRing B] [StarModule d2.k B] [FiniteDimensional d2.k B]
    (C : AutomorphyLiftingStatement.AdConj d2.k) (A : UnitaryTraceComparison.Arch p (E := d2.k) B) (F : Frame p B C Sf) (l : HighestWeightDatum A)
    (π₀ : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (σ₀ : ∀ w : AdelicSymplecticBasics.Pl d2.k, AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin p) w)) : Prop :=
  UnitaryLift.Unr d2.k ∧ Datum B p C Sf ∧ (∀ w, AutomorphyLiftingStatement.conjPlace d2.k w = w → Hyp B p C w (F.K ⊓ LocalUnitarySubgroup₂ B C w)) ∧
  (∀ τ j, l.a τ j = ((κ : ℤ) - 1) * ((d3.b : ℤ) - j.val)) ∧
  (∀ w : AdelicSymplecticBasics.Pl d2.k, (p : 𝓞 d2.k) ∈ w.asIdeal → AutomorphyLiftingStatement.conjPlace d2.k w ≠ w ∧ w ∉ Sf) ∧
  (p : 𝓞 d2.k) ∈ w₀.asIdeal ∧ (p : 𝓞 d2.k) ∉ w₀.asIdeal ^ 2 ∧ SymplecticTransfer.qv w₀ = (p : ℝ) ^ 2 ∧
  (p : 𝓞 d2.k) ∈ w₁.asIdeal ∧ SymplecticTransfer.qv w₁ = (p : ℝ) ^ 2 ∧ w₀ ≠ w₁ ∧ w₀ ≠ AutomorphyLiftingStatement.conjPlace d2.k w₁ ∧
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ p 1, IsOfFinOrder g → g = 1) ∧
  ArtinGalois.UnitaryFormCount.Cst F l π₀ σ₀ ∧ (∀ w ∉ Sf, AutomorphyLiftingStatement.conjPlace d2.k w ≠ w → (σ₀ w).Sph) ∧
  (∀ w ∉ Sf, AutomorphyLiftingStatement.conjPlace d2.k w ≠ w → ∀ a₀, SatOf w f₀.φ a₀ → AutomorphicTensorProduct.sat (σ₀ w) = a₀) ∧
  (∀ w ∈ Sf, ∀ σ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin p) w), IsUnramifiedTwist σ' (σ₀ w) → AutomorphicRepresentationsGL.SC σ' ∧ ConductorExponentLe e₀ σ')
end

def localGeneralLinearRep {k : CharactersWithLocalConditions.Fld} [NumberField k] {w : AdelicSymplecticBasics.Pl k} {N : ℕ} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w) :=
  ⟨σ.V, σ.π⟩

def Theta : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (w : AdelicSymplecticBasics.Pl k) (N e : ℕ) (ϖ : (LocalCorrespondence.lf w).Kˣ)
  (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf w)) ℂ) (β : Matrix (Fin N) (Fin N) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf w))), 2 ≤ e → RamanujanSelberg.Unif w ϖ →
  ∃ θ : AutomorphicComparison.GLv (Fin N) w → ℂ, (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (e - 1), ∀ h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (e - 1), θ (g * h) = θ g * θ h) ∧
    (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N e, θ g = 1) ∧
    (∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N, ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β σ = ArtinGalois.UnitaryFormCount.mlt (e - 1) θ (localGeneralLinearRep σ)) ∧
    SymplecticTransfer.qv w ^ (N ^ 2 * (e - 2)) ≤ ((UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (e - 1)).relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N 1) : ℝ)

def Group : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (κ : ℕ) [IsCMField d2.k] Sf f₀ r₀
  (w₀ w₁ w₁' : RamanujanSelberg.Pl d2.k), 0 < κ → Base d3 κ Sf f₀ r₀ → w₀.asIdeal = d3.v0.under (𝓞 d2.k) →
  w₁.asIdeal = d3.v1.under (𝓞 d2.k) → UnitaryTraceFormula.IsConjugatePlace w₁ w₁' →
  ∀ e₀ : ℕ,
  ∀ (B : Type) [DivisionRing B] [Algebra d2.k B] [StarRing B] [StarModule d2.k B] [FiniteDimensional d2.k B]
    (C : AutomorphyLiftingStatement.AdConj d2.k) (A : UnitaryTraceComparison.Arch p (E := d2.k) B) (F : Frame p B C Sf) (l : HighestWeightDatum A) π₀ σ₀,
    Ok d3 κ Sf f₀ w₀ w₁ e₀ B C A F l π₀ σ₀ →
  ∃ c : ℕ, ∀ (r : ℕ) (π : Fin r → Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ))
    (σ : Fin r → ∀ w : AdelicSymplecticBasics.Pl d2.k, AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin p) w)) (Pi : Fin r → AutomorphicRepresentationsGL.Cusp d2.k (Fin p)), iSupIndep π →
    (∀ y, ArtinGalois.UnitaryFormCount.Cst F l (π y) (σ y) ∧ UnitaryBaseChange.IsUnitaryBaseChangeOf Sf l.a (π y) (Pi y) ∧
      ∀ w ∉ Sf, w ≠ w₁ → w ≠ AutomorphyLiftingStatement.conjPlace d2.k w₁ → ((Pi y).loc w).Sph) →
    ∀ y₀, (Finset.univ.filter fun y => ∀ w ∉ Sf, w ≠ w₁ → w ≠ AutomorphyLiftingStatement.conjPlace d2.k w₁ →
      AutomorphicTensorProduct.sat ((Pi y).loc w) = AutomorphicTensorProduct.sat ((Pi y₀).loc w)).card ≤ c

end ArtinGalois.GL
