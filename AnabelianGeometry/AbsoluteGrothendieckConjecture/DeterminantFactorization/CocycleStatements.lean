import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.PadicLogarithm.Statement
namespace AbsoluteGrothendieck.DeterminantFactorization
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def grp {h : ℕ} (y : Fin h → ℤ_[p]) : padicIntMvPowerSeries p h := ∏ j, onePlusXPadicPow p j (y j)
def push {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) (f : padicIntMvPowerSeries p j) : padicIntMvPowerSeries p h :=
  MvPowerSeries.subst (fun i : Fin j => grp p (y i) - 1) f
def ev {h : ℕ} (ξ : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) : ℂ_[p] := evalPadicIntSeries p (fun i => ξ i - 1) f
def Tor {h : ℕ} (ξ : Fin h → ℂ_[p]) : Prop := ∃ n : ℕ, ∀ i, ξ i ^ p ^ n = 1
def lin {h : ℕ} (f : padicIntMvPowerSeries p h) : Fin h → ℤ_[p] := fun i => coeff (Finsupp.single i 1) f
def IsIntegralLogarithm {h : ℕ} (c ν : padicIntMvPowerSeries p h) : Prop :=
  (p : ℚ_[p]) • ν.map PadicInt.Coe.ringHom = (p : ℚ_[p]) • AbsoluteGrothendieck.ConfigurationProductFibres.formalLogarithm p (c.map PadicInt.Coe.ringHom) -
    AbsoluteGrothendieck.ConfigurationProductFibres.formalLogarithm p (AbsoluteGrothendieck.ConfigurationProductFibres.frob p (c.map PadicInt.Coe.ringHom))
def tw (j : ℕ) (σ : padicInertiaSubgroup p) : Matrix (Fin j) (Fin j) ℤ_[p] := inertiaCyclotomicCharVal p σ • (1 : Matrix (Fin j) (Fin j) ℤ_[p])
def Act {h : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) : Prop :=
  IsOpen (H : Set (padicInertiaSubgroup p)) ∧ a 1 = 1 ∧ (∀ σ ∈ H, ∀ τ ∈ H, a (σ * τ) = a τ * a σ) ∧
    ∀ i j : Fin h, ContinuousOn (fun σ => a σ i j) H
def Cont {h : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h) : Prop :=
  ∀ I : Fin h →₀ ℕ, ContinuousOn (fun σ => coeff I (ν σ)) H
def IsAugmentationAddCocycle {h : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h) : Prop :=
  Cont p H ν ∧ (∀ σ ∈ H, constantCoeff (ν σ) = 0) ∧ ∀ σ ∈ H, ∀ τ ∈ H, ν (σ * τ) = ν σ + push p (a σ) (ν τ)
def IsOneUnitMulCocycle {h : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (c : padicInertiaSubgroup p → padicIntMvPowerSeries p h) : Prop :=
  Cont p H c ∧ (∀ σ ∈ H, constantCoeff (c σ) = 1) ∧ ∀ σ ∈ H, ∀ τ ∈ H, c (σ * τ) = c σ * push p (a σ) (c τ)
def HasSenWeight (f : padicInertiaSubgroup p → ℂ_[p]) (γ : ℂ_[p]) : Prop :=
  ∃ (H' : Subgroup (padicInertiaSubgroup p)) (v : ℂ_[p]), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧
    ∀ σ ∈ H', f σ - γ * padicLogSeries p (padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ)) = σ • v - v
def HasCharacterSenWeights {h : ℕ} (c : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (γ : (Fin h → ℂ_[p]) → ℂ_[p]) : Prop :=
  ∀ ξ : Fin h → ℂ_[p], Tor p ξ → HasSenWeight p (fun σ => padicLogSeries p (ev p ξ (c σ))) (γ ξ)
def HasCocycleWeights {h : ℕ} (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (γ : (Fin h → ℂ_[p]) → ℂ_[p]) : Prop :=
  γ 1 = 0 ∧ ∀ ξ : Fin h → ℂ_[p], Tor p ξ → HasSenWeight p (fun σ => ev p ξ (ν σ)) (γ ξ - γ (ξ ^ p) / p)
def IsIntegralOnTorsionPoints {h : ℕ} (γ : (Fin h → ℂ_[p]) → ℂ_[p]) : Prop := ∀ ξ : Fin h → ℂ_[p], Tor p ξ → ∃ k : ℤ, γ ξ = k

def HomWeightExistsUnique : Prop := p ≠ 2 → ∀ (H : Subgroup (padicInertiaSubgroup p)) (la : padicInertiaSubgroup p → ℚ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
  ContinuousOn la H → (∀ σ ∈ H, ∀ τ ∈ H, la (σ * τ) = la σ + la τ) →
    (∃! w : ℂ_[p], HasSenWeight p (fun σ => algebraMap ℚ_[p] ℂ_[p] (la σ)) w) ∧
    (∀ w : ℂ_[p], HasSenWeight p (fun σ => algebraMap ℚ_[p] ℂ_[p] (la σ)) w → ∀ σ ∈ H, σ • w = w) ∧
    (HasSenWeight p (fun σ => algebraMap ℚ_[p] ℂ_[p] (la σ)) 0 → ∀ σ ∈ H, la σ = 0)
def LevelWeightCoefficients : Prop := p ≠ 2 → ∀ (h : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (n : ℕ), Act p H a → IsAugmentationAddCocycle p H a ν →
    ∃ (Gn : Subgroup (padicInertiaSubgroup p)) (ω : (Fin h → ZMod (p ^ n)) → padicInertiaSubgroup p → ℤ_[p]),
      IsOpen (Gn : Set (padicInertiaSubgroup p)) ∧ (∀ σ, σ ∈ Gn ↔ σ ∈ H ∧ isTrivialModPow p a n σ) ∧
      (∀ b, ContinuousOn (ω b) Gn ∧ ∀ σ ∈ Gn, ∀ τ ∈ Gn, ω b (σ * τ) = ω b σ + ω b τ) ∧
      (∀ σ ∈ H, ∀ ξ : Fin h → ℂ_[p], (∀ i, ξ i ^ p ^ n = 1) →
        ev p ξ (ν σ) = ∑ᶠ b : Fin h → ZMod (p ^ n), padicIntToComplexPadic p (ω b σ) * ∏ i, ξ i ^ (b i).val) ∧
      ∀ w : (Fin h → ZMod (p ^ n)) → ℂ_[p], (∀ b, HasSenWeight p (fun σ => padicIntToComplexPadic p (ω b σ)) (w b)) →
        ∀ ξ : Fin h → ℂ_[p], (∀ i, ξ i ^ p ^ n = 1) → ∀ δ : ℂ_[p],
          HasSenWeight p (fun σ => ev p ξ (ν σ)) δ ↔ δ = ∑ᶠ b : Fin h → ZMod (p ^ n), w b * ∏ i, ξ i ^ (b i).val
def WeightDetermination : Prop := p ≠ 2 → ∀ (h : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (c ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h), Act p H a → IsOneUnitMulCocycle p H a c → (∀ σ ∈ H, IsIntegralLogarithm p (c σ) (ν σ)) →
    IsAugmentationAddCocycle p H a ν ∧ (∃ γ : (Fin h → ℂ_[p]) → ℂ_[p], HasCharacterSenWeights p c γ) ∧
      ∀ γ : (Fin h → ℂ_[p]) → ℂ_[p], HasCharacterSenWeights p c γ ↔ HasCocycleWeights p ν γ

def SpansSummandWithSumRelation {h n : ℕ} (x : Fin n → Fin h → ℤ_[p]) : Prop :=
  ∑ c, x c = 0 ∧ ∀ t : Fin n → ℤ_[p], ∑ c, t c = 0 → ∃ l : Fin h → ℤ_[p], ∀ c, l ⬝ᵥ x c = t c
def Cusps {h n : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (x : Fin n → Fin h → ℤ_[p]) : Prop := SpansSummandWithSumRelation p x ∧ ∀ σ ∈ H, ∀ c, x c ᵥ* a σ = inertiaCyclotomicCharVal p σ • x c
def cuspWeightSum {h n : ℕ} (x : Fin n → Fin h → ℤ_[p]) (φ : Fin n → ℂ_[p] → ℂ_[p]) (ξ : Fin h → ℂ_[p]) : ℂ_[p] :=
  ∑ c, φ c (ev p ξ (grp p (x c)))
def DetData {h n : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (x : Fin n → Fin h → ℤ_[p]) (c : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (φ : Fin n → ℂ_[p] → ℂ_[p]) : Prop :=
  Act p H a ∧ Cusps p H a x ∧ IsOneUnitMulCocycle p H a c ∧ (∀ e, φ e 1 = 0) ∧ HasCharacterSenWeights p c (cuspWeightSum p x φ) ∧ IsIntegralOnTorsionPoints p (cuspWeightSum p x φ)
def IsFoxMatrixOfAction {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F) {d : ℕ}
    (b : Fin d → (⊤ : Subgroup F)) (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (padicIntMvPowerSeries p d)) : Prop :=
  isSemilinearModuleData p H0 a U ∧
  (∀ (σ : H0) (l : F → ℤ_[p]), IsHom p ⊤ l → ∀ i, l (ρ σ (b i : F)) = ∑ j, a σ i j * l (b j : F)) ∧
  ∀ (σ : H0) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ), IsPPowerOrderChar p ⊤ ψ → ∀ φ ∈ crossedHomSubmodule p ⊤ ψ, ∀ j,
    φ ⟨ρ σ (b j : F), Subgroup.mem_top _⟩ = ∑ i, φ (b i) * ev p (fun k => (ψ (b k) : ℂ_[p])) (U σ i j)
def Coord {F : Type} [Group F] [TopologicalSpace F] {d n : ℕ} (b : Fin d → (⊤ : Subgroup F)) (x : Fin n → F)
    (xv : Fin n → Fin d → ℤ_[p]) : Prop :=
  ∀ l : F → ℤ_[p], IsHom p ⊤ l → ∀ c, l (x c) = ∑ i, xv c i * l (b i : F)

def DeterminantStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → GaloisEigenclassElements p ρ ⊆ Cusp x →
    ∀ (d : ℕ) (b : Fin d → (⊤ : Subgroup F)), IsFreeProPBasis p ⊤ d b →
    (∃ a U xv, IsFoxMatrixOfAction p ρ b a U ∧ Coord p b x xv) ∧
    ∀ (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]) (U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (padicIntMvPowerSeries p d))
      (xv : Fin n → Fin d → ℤ_[p]), IsFoxMatrixOfAction p ρ b a U → Coord p b x xv →
      ∃ (H : Subgroup (padicInertiaSubgroup p)) (w : ℤ) (c : padicInertiaSubgroup p → padicIntMvPowerSeries p d) (φ : Fin n → ℂ_[p] → ℂ_[p]), H ≤ H0 ∧
        (∀ σ ∈ H, (U σ).det = C ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) * c σ) ∧ DetData p H a xv c φ ∧
        ∀ (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (r : ℕ) (ks : Fin r → ℤ), IsPPowerOrderChar p ⊤ ψ → HasCohomologyWeights p ρ ⊤ ψ r ks →
          ∑ e, φ e (ψ ⟨x e, Subgroup.mem_top _⟩ : ℂ_[p]) = ((∑ i, ks i - w : ℤ) : ℂ_[p])
def CocycleSupportDecomposition : Prop := p ≠ 2 → ∀ (h n : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (x : Fin n → Fin h → ℤ_[p]) (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (φ : Fin n → ℂ_[p] → ℂ_[p]), 3 ≤ n →
    Act p H a → Cusps p H a x → IsAugmentationAddCocycle p H a ν → (∀ e, φ e 1 = 0) → HasCocycleWeights p ν (cuspWeightSum p x φ) →
    ∃ (μ : padicIntMvPowerSeries p h) (νc : Fin n → padicInertiaSubgroup p → padicIntMvPowerSeries p 1), constantCoeff μ = 0 ∧
      (∀ e, IsAugmentationAddCocycle p H (tw p 1) (νc e) ∧ HasCocycleWeights p (νc e) fun ξ => φ e (ξ 0)) ∧
      ∀ σ ∈ H, ν σ = ∑ e, push p ![x e] (νc e σ) + (push p (a σ) μ - μ)
def IntegralWeightSums : Prop := ∀ (h n : ℕ) (x : Fin n → Fin h → ℤ_[p]) (φ : Fin n → ℂ_[p] → ℂ_[p]), 3 ≤ n → SpansSummandWithSumRelation p x →
    (∀ e, φ e 1 = 0) → IsIntegralOnTorsionPoints p (cuspWeightSum p x φ) → ∀ ζ ζ' : ℂ_[p], Tor p ![ζ, ζ'] → ∀ e e' : Fin n,
      (e ≠ e' → ∃ k : ℤ, φ e ζ + φ e' ζ⁻¹ = k) ∧
      (∀ e'' : Fin n, e ≠ e' → e ≠ e'' → e' ≠ e'' → ∃ k : ℤ, φ e ζ + φ e' ζ' + φ e'' (ζ * ζ')⁻¹ = k) ∧
      ∃ k : ℤ, φ e ζ - φ e' ζ = k

end
end AbsoluteGrothendieck.DeterminantFactorization
