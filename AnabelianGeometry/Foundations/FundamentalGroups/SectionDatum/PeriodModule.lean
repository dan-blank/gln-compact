import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Tripod
noncomputable section
open Classical Matrix Filter IntermediateField
namespace PadicSections.G.SectionDatumSenTheory
open PadicSections.G.HR
section D
variable {l : ℕ} [Fact l.Prime] (E : PruferCharEmbedding l)
structure PeriodModuleDatum (ψ : Au l → PruferNode l 2 → ℂ_[l]) (p : PruferNode l 2 → ℂ_[l]) : Prop where
  isR : ∀ σ, Iso σ → IsIwasawaFunction₂ E (ψ σ) ∧ ψ σ 0 = 1 ∧ (∀ x, ψ σ x * σ (p x) = p x) ∧
    ∀ τ, Iso τ → ∀ x, ψ (σ * τ) x = ψ σ x * σ (ψ τ x)
  val : ∀ x, (1 ≤ sm x → p x = 0) ∧ (x 0 = 0 ∨ x 1 = 0 → ‖p x‖ = 1)
  od : ∀ θ, HasGrowthOrder E (fr θ) (fun x : PruferNode l 1 => p ![x 0, θ]) ∧ HasGrowthOrder E (fr θ) fun x : PruferNode l 1 => p ![θ, x 0]
  du : ∃ N, Bd E 1 N ∧ (∀ θ, ‖N ![0, θ]‖ = ‖S E θ‖ ∧ ‖N ![θ, 0]‖ = ‖S E θ‖) ∧ ∀ σ, Iso σ → ∀ x, x 0 ≠ 0 → x 1 ≠ 0 →
    chi σ * ψ σ x * ψ σ (-x) * σ (N x / (S E (x 0) * S E (x 1))) = N x / (S E (x 0) * S E (x 1))
  dg : l ≠ 2 → ∀ β : PruferNode l 1 → ℂ_[l], Rts ![4⁻¹] β → HasGrowthOrder E (1 / 2) fun x => β x * p ![x 0, x 0]
variable {E}
variable {F : Type} [Field F] {n r s : ℕ} {a : Fin n → Option F} {e : PruferGroup l → F} {q : Fin r → MarkedLineTower l a} {b : Fin s → Fin r}
def IsDerivationInT (D : MarkedLineTower l a → MarkedLineTower l a) : Prop := (∀ y z, D (y + z) = D y + D z ∧ D (y * z) = y * D z + z * D y) ∧
  (∀ c, D (cM l a c) = 0) ∧ D (tM l a) = 1
def rs (ι : F →+* ℂ_[l]) (b : F) (ρ : ℝ) (μ : F →₀ F) : ℂ_[l] := μ.sum fun c v => if ‖ι (c - b)‖ < ρ then ι v else 0
variable (X : FoxCrossedHom E e q b) (ι : F →+* ℂ_[l])
def IsTowerDerivationSetting (_X : FoxCrossedHom E e q b) (ι : F →+* ℂ_[l]) (p u : Fin r → F) (D : MarkedLineTower l a → MarkedLineTower l a) : Prop := IsTowerOverLine e q b ∧
  (∀ y, ι (e y) = E.1 y) ∧ (∀ j, q j = cM l a (u j) * (tM l a - cM l a (p j))) ∧ IsDerivationInT D
def FixesLevel (m : ℕ) (g : MarkedLineGaloisGroup l a) : Prop := ∀ x, l ^ m • x = 0 → X.κ g x = 0
def HasOrdersDivisibleOffCusps (m k : ℕ) (h : MarkedLineTower l a) : Prop := h ≠ 0 ∧ (∀ g, FixesLevel X m g → g h = h) ∧ ∀ W : PuncturedLineTowerPlace l a,
  (∀ c, some c ∉ Set.range a → W.1.valuation (tM l a - cM l a c) < 1 →
    ∃ j : ℤ, W.1.valuation h = W.1.valuation (tM l a - cM l a c) ^ ((l : ℤ) ^ k * j)) ∧
  (tM l a ∉ W.1 → ∃ j : ℤ, W.1.valuation h ^ l ^ m = W.1.valuation (tM l a) ^ ((l : ℤ) ^ k * j))
def IsDlogEigenpartResidue (D : MarkedLineTower l a → MarkedLineTower l a) (m : ℕ) (h : MarkedLineTower l a) (x : PruferNode l r) (μ : F →₀ F) : Prop :=
  ∀ T : Finset (MarkedLineGaloisGroup l a), (∀ g, ∃! f, f ∈ T ∧ FixesLevel X m (f⁻¹ * g)) →
    ∑ f ∈ T, cM l a (e (-X.κ f x)) * f (D h / h) = X.ρ x * μ.sum fun c v => cM l a v / (tM l a - cM l a c)
def KummerCharacterEqFoxCoefficient (i : Fin s) (m k : ℕ) (h : MarkedLineTower l a) : Prop := ∃ (y : MarkedLineTower l a) (w : PruferGroup l), y ≠ 0 ∧ y ^ l ^ k = h ∧
  fr w * (l : ℝ) ^ (k + 1) = 1 ∧ ∀ g, FixesLevel X m g → ∃ j : ℤ, g y = cM l a (e (j • l • w)) * y ∧
    ‖(j : ℂ_[l]) - ((l : ℂ_[l]) ^ (r * m))⁻¹ * ∑ᶠ x ∈ {x : PruferNode l r | l ^ m • x = 0}, X.d g x i‖ ≤ ((l : ℝ) ^ k)⁻¹
def Sep (p : Fin r → F) (δ : ℝ) : Prop := 0 < δ ∧ ∀ i j, i ≠ j → δ ≤ ‖ι (p i - p j)‖
def IsLimitOfCuspResidues (p : Fin r → F) (D : MarkedLineTower l a → MarkedLineTower l a) (P : PruferNode l r → Matrix (Fin s) (Fin r) ℂ_[l]) : Prop :=
  ∀ δ, Sep ι p δ → ∀ m, ∃ K : ℝ, ∀ i c k h x μ, KummerCharacterEqFoxCoefficient X i m k h → l ^ m • x = 0 → IsDlogEigenpartResidue X D m h x μ →
    ‖P x i c - rs ι (p c) δ μ‖ ≤ K / (l : ℝ) ^ k
structure Per (p u : Fin r → F) (P : PruferNode l r → Matrix (Fin s) (Fin r) ℂ_[l]) : Prop where
  eqv : ∀ φ g σ U κ, X.Adm φ g σ → (∀ c, ι (g c) = σ (ι c)) → X.Act φ σ U → IsKummerCharacter₄ e X.ρ φ κ →
    ∀ x, E.1 (κ x) • (U x * (P x).map σ) = P x
  momentEqZero : ∀ x i (j : ℕ), j ≤ sm x → ∑ c, P x i c * ι (p c) ^ j = 0
  axs : ∀ x i c v, x c = 0 → (X.W c).1.valuation (X.ρ x - cM l a v) < 1 → ι v * P x i c = -X.d (X.γ c) x i
  od : ∀ i c θ β, Rts (fun j => if j = c then 1 else ι (u j * (p c - p j))) β →
    (HasGrowthOrder E (fr θ) fun x => β x * P (Function.update x c θ) i c) ∧ ∀ (δ : ℝ) (m₀ m : ℕ), 0 < δ →
      (∀ j, j ≠ c → δ ≤ ‖ι (p c - p j)‖) → l ^ m₀ • θ = 0 → m₀ ≤ m →
      Lam E m ((l : ℝ) ^ (m₀ + 3) / (δ * ‖ι (u c)‖) ^ fr θ * (l : ℝ) ^ (fr θ * m)) fun x => β x * P (Function.update x c θ) i c
end D
def D3 : Prop := ∀ (l n r s : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (F : Type) [Field F] (a : Fin n → Option F) (e : PruferGroup l → F)
    (q : Fin r → MarkedLineTower l a) (b : Fin s → Fin r) (X : FoxCrossedHom E e q b) (ι : F →+* ℂ_[l]) (p u : Fin r → F) (D : MarkedLineTower l a → MarkedLineTower l a),
    IsTowerDerivationSetting X ι p u D → ∀ m k h, HasOrdersDivisibleOffCusps X m k h →
  (∃ R : PruferNode l r →₀ RatFunc F, h = (R.sum fun x c => algebraMap (RatFunc F) (MarkedLineTower l a) c * X.ρ x) ∧
    ∀ x ∈ R.support, ∀ g : MarkedLineGaloisGroup l a, g h = h → X.κ g x = 0) ∧ ∀ x, l ^ m • x = 0 →
  (∃! μ, IsDlogEigenpartResidue X D m h x μ) ∧ ∀ μ, IsDlogEigenpartResidue X D m h x μ →
    (∀ c, some c ∉ Set.range a → ‖ι (μ c)‖ * ∏ j, ‖ι (u j * (c - p j))‖ ^ fr (x j) ≤ ((l : ℝ) ^ k)⁻¹) ∧
    ∀ i : ℕ, i ≤ sm x → ‖ι (μ.sum fun c v => v * c ^ i)‖ * ∏ j, ‖ι (u j)‖ ^ fr (x j) ≤ (l : ℝ) ^ m / (l : ℝ) ^ k
def D5 : Prop := ∀ (l n r s : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (F : Type) [Field F] (a : Fin n → Option F) (e : PruferGroup l → F)
    (q : Fin r → MarkedLineTower l a) (b : Fin s → Fin r) (X : FoxCrossedHom E e q b) (ι : F →+* ℂ_[l]) (p u : Fin r → F) (D : MarkedLineTower l a → MarkedLineTower l a),
    IsTowerDerivationSetting X ι p u D → ∀ i m k, (∃ h, KummerCharacterEqFoxCoefficient X i m k h) ∧ ∀ h, KummerCharacterEqFoxCoefficient X i m k h → HasOrdersDivisibleOffCusps X m k h ∧
  ∀ x μ c v, l ^ m • x = 0 → IsDlogEigenpartResidue X D m h x μ → x c = 0 → (X.W c).1.valuation (X.ρ x - cM l a v) < 1 →
    ‖ι (v * μ (p c)) + X.d (X.γ c) x i‖ ≤ (l : ℝ) ^ m / (l : ℝ) ^ k
def D6 : Prop := ∀ (l n r s : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (F : Type) [Field F] (a : Fin n → Option F) (e : PruferGroup l → F)
    (q : Fin r → MarkedLineTower l a) (b : Fin s → Fin r) (X : FoxCrossedHom E e q b) (ι : F →+* ℂ_[l]) (p u : Fin r → F) (D : MarkedLineTower l a → MarkedLineTower l a),
    IsTowerDerivationSetting X ι p u D → ∃ P, IsLimitOfCuspResidues X ι p D P
def P1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) ψ p, PeriodModuleDatum E ψ p → ∀ x, ∃ y : ℂ_[l], (sm x < 1 → y = p x) ∧
  ‖y‖ = (l : ℝ) ^ ((if 1 ≤ sm x then 1 / ((l : ℝ) - 1) else 0) - PP x) ∧
  ∀ σ, Iso σ → ψ σ x * (if 1 ≤ sm x then chi σ else 1) * σ y = y
end PadicSections.G.SectionDatumSenTheory
