import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Parts.Rows
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.PeriodBound.Statement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone MumfordTateTateForms
universe u v

variable {K : IntermediateField ℚ ℂ} {g : ℕ}

def Om' (Δ : PolarisedTorusThetaData K g) : Matrix (Fin (g + g)) (Fin (g + g)) ℂ := Δ.per⁻¹ᵀ
def chC (Δ : PolarisedTorusThetaData K g) (N : ℕ) (x : Fin (g + g) → ZMod N) (a : Fin (g + g) → ℤ) (d : Fin (g + g) →₀ ℕ) : ℂ :=
  ee (∑ i, (a i : ℝ) * pt N x i) * ∏ i, (Om' Δ *ᵥ fun k => (a k : ℂ)) i ^ d i / ((d i).factorial : ℂ)
def evJ (Δ : PolarisedTorusThetaData K g) (N : ℕ) (x : Fin (g + g) → ZMod N) (f : (Fin (g + g) → ℤ) → ℂ) (d : Fin (g + g) →₀ ℕ) : ℂ :=
  ∑' a, f a * chC Δ N x a d
def Gau {n : ℕ} (B c : ℝ) (f : (Fin n → ℤ) → ℂ) : Prop := ∀ a, ‖f a‖ ≤ B * Real.exp (-c * ∑ i, (a i : ℝ) ^ 2)
def frequencyVector {n : ℕ} (m : ℕ) (a : Fin n × Bool) : Fin n → ℤ := Pi.single a.1 (if a.2 then (m : ℤ) else 1)

structure PDat (Δ : PolarisedTorusThetaData K g) (L : Type) [Field L] [NumberField L] (C c ν D h : ℝ) (N T m : ℕ) where
  ι : L →+* ℂ
  κ : K →+* L
  ι_κ : ∀ x, ι (κ x) = x
  ζ : L
  ι_ζ : ι ζ = ee (1 / N)
  ext : ∀ σ : L →+* ℂ, (∀ x, σ (κ x) = x) → ∃ γ : ℂ ≃ₐ[K] ℂ, ∀ x, γ (ι x) = σ x
  through : ∀ γ : ℂ ≃ₐ[K] ℂ, (∀ x, γ (ι x) = ι x) → Δ.X.r N γ = 1
  small : Small L (C * Real.log N) ∧ Real.log (card (B L)) ≤ C * Real.log N
  f : Fin (g + g) × Bool → (Fin (g + g) → ZMod N) → (Fin (g + g) →₀ ℕ) → L
  den : Fin (g + g) × Bool → (Fin (g + g) → ZMod N) → L
  ne : ∀ a x, f a x 0 ≠ 0 ∧ den a x ≠ 0
  den_int : ∀ a x, IsIntegral ℤ (den a x) ∧ ∀ σ : L →+* ℂ, ‖σ (den a x)‖ ≤ Real.exp h
  num_int : ∀ a x d, d.degree ≤ T → IsIntegral ℤ (den a x * f a x d) ∧ ∀ σ : L →+* ℂ, ‖σ (den a x * f a x d)‖ ≤ Real.exp h
  equiv : ∀ a x d (γ : ℂ ≃ₐ[K] ℂ), d.degree ≤ T → γ (ι (f a x d)) = ι (f a (Δ.X.r N γ *ᵥ x) d)
  α : Fin (g + g) × Bool → (Fin (g + g) → ℤ) → ℂ
  β : (Fin (g + g) → ℤ) → ℂ
  gau : (∀ a, Gau (Real.exp h) c (α a)) ∧ Gau (Real.exp C) c β
  Good : Finset (Fin (g + g) → ZMod N)
  share : (1 - ν) * (N : ℝ) ^ (g + g) ≤ Good.card
  val : ∀ a, ∀ x ∈ Good, ∀ d, d.degree ≤ T →
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, evJ Δ N x β p.1 * ι (f a x p.2) = evJ Δ N x (α a) d
  low : ∀ x ∈ Good, Real.exp (-C * Real.log N) ≤ ‖evJ Δ N x β 0‖
  near : ∀ a, ∀ x ∈ Good, ∀ d, d.degree ≤ T → ‖ι (f a x d) - chC Δ N x (frequencyVector m a) d‖ ≤ Real.exp (-D)

structure Big (Δ : PolarisedTorusThetaData K g) {J : Type} [Fintype J] {j : J → ℕ} (Cr : Carrier (g + g) j) (s : ℕ) (gap : ℝ) : Type 1 where
  unit : IsUnit Δ.per
  Kd : Type
  [fin : Fintype Kd]
  S : Setup Cr.R Kd
  D : Rd S s
  m : ℕ → ℕ
  ϱ : ℕ → ℕ
  k : Cr.R → ℕ → Kd
  sp : D.sp = Cr.sp
  Tp : D.Tp = Set.range Cr.top
  R₁ : D.R₁ = {r | r ≠ Cr.sp 1 ∧ r ≠ Cr.sp 2}
  k_inj : ∀ r r', ∀ c ≤ Cr.lv r, ∀ c' ≤ Cr.lv r', k r c = k r' c' → r = r' ∧ c = c'
  num : ∀ i, 2 ≤ m i ∧ m i ∣ ϱ i ∧ D.ν i (Cr.sp 0) = 1 ∧ Real.log (ϱ i / m i) ≤ gap * S.LevelLogScale i ∧ ∀ r,
    (r ≠ Cr.sp 0 → D.ν i r * ϱ i ^ Cr.co r = S.N i) ∧ ∀ c ≤ Cr.lv r, m i ∣ S.M i (k r c) ∧
      S.M i (k r c) * ϱ i ^ (Cr.lv r + Cr.co r) = S.N i
  C : ℝ
  c : ℝ
  c_pos : 0 < c
  ν : ℕ → ℝ
  ν_to : Tendsto ν atTop (𝓝 0)
  dp : ℕ → ℝ
  dp_ge : Tendsto (fun i => S.H₀ i / dp i) S.U (𝓝 0)
  ϱ_le : ∀ i, ϱ i ≤ S.N i
  pos : ∀ i, 1 ≤ dp i ∧ 0 < ϱ i
  dat : ∀ i, PDat Δ (S.L i) C c (ν i) (dp i) (S.H i) (S.N i) (S.T i) (m i)
attribute [instance] Big.fin

namespace Big
open Setup Arena
variable {Δ : PolarisedTorusThetaData K g} {J : Type} [Fintype J] {j : J → ℕ} {Cr : Carrier (g + g) j} {s : ℕ} {gap : ℝ} (E : Big Δ Cr s gap)
structure Eye where
  V : E.S.reg.tower.Sight
  et : ∀ i, E.S.H₀ i ≤ V.s.et i
  γ : ∀ i, V.P i → (ℂ ≃ₐ[K] ℂ)
  σ_eq : ∀ i p x, V.σ i p x = γ i p ((E.dat i).ι x)
  k : ∀ i, V.P i → E.S.G i
  k_eq : ∀ i p, (k i p).1 = Aff.lin (Cr.θ _ (Δ.rho (E.S.N i) (γ i p))ᵀ)
  a : (Matrix Cr.R Cr.R ℂ)ˣ
  a_det : a.1.det = 1
  a_eq : ∃ z : ℂ, a.1 = Cr.θ ℂ (Om' Δ) * diagonal (Function.update 1 (Cr.sp 0) z)
variable {E}
def Eye.Shallow (O : E.Eye) : Prop := ∀ i, O.V.s.r i ≤ E.dp i
def Eye.Deep (O : E.Eye) : Prop := (∀ i, E.S.H i ≤ O.V.s.et i) ∧ Tendsto (fun i => √(O.V.s.r i) / E.ϱ i) E.S.U (𝓝 0) ∧
  O.V.s.NormalizedTendsto (fun i => E.S.H i * card ((E.S.G i × E.S.σ i) × B (E.S.L i))) 0
def Eye.red (O : E.Eye) {A : Arith} {Ar : Arena A E.S} (Lk : Ar.Lk O.V) (x : Ar.W.X) : Lk.Y :=
  sub Lk O.k (E.S.gl O.a) (Lk.red x)
def sh (E : Big Δ Cr s gap) (i : Cr.ι) (a : ℕ → Fin (g + g) → ℤ) : E.S.IntegralAffineSequences := fun n =>
  Aff.nil (∑ b, a n b • Cr.A i b) (by simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Cr.sq, _root_.smul_zero, Finset.sum_const_zero])
variable (E)
end Big

end HeightLimitLattices
