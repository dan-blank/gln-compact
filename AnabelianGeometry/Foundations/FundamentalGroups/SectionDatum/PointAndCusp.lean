import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.GeometricSection
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.FourierCoefficients
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.UltrametricLemma
noncomputable section
open Classical Matrix Filter Finset
namespace PadicSections.G.PointAndCuspSections
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR
section A
variable {F : Type} [CommRing F]
def ForwardDifferencesDivisible (l : ℕ) (x : F) (k : ℕ) (φ : ℕ → F) : Prop := ∀ i n, x ^ (k + i * l) ∣ (fwdDiff 1)^[i] φ n
def gl (l : ℕ) (T : F) : F := ∑ i ∈ Ico 1 l, (i : F) ^ (l - 2) * T ^ i
def pr (b : ℕ → F) (N : ℕ) (b' : ℕ → F) (n : ℕ) : F := (∏ ν ∈ range n, b ν) * ∏ ν ∈ Ico n N, b' ν
end A
def E1 : Prop := ∀ (l : ℕ) (F : Type) [CommRing F] (x : F) (k k' : ℕ) (φ ψ : ℕ → F), ForwardDifferencesDivisible l x k φ →
  (ForwardDifferencesDivisible l x k' ψ → ForwardDifferencesDivisible l x (k + k') (φ * ψ) ∧ ForwardDifferencesDivisible l x (min k k') (φ - ψ)) ∧ ForwardDifferencesDivisible l x (k + l) (fwdDiff 1 φ) ∧
  ForwardDifferencesDivisible l x k (fun n => φ (n + 1)) ∧ ∀ z t t' : F, x ^ (l + k') ∣ z - 1 → x ^ k' ∣ t - t' → ForwardDifferencesDivisible l x k' fun n => t * z ^ n - t'
def E2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [CommRing F] (x T t z : F), l ≠ 2 → (l : F) = 0 → x ^ l ∣ t - 1 → x ^ l ∣ z - 1 →
  ForwardDifferencesDivisible (l - 1) x l fun n => (∏ c ∈ range l, (T - t * z ^ n * (1 + x) ^ c)) - (T - 1) ^ l - x ^ (l - 1) * gl l T
def E3 : Prop := ∀ (s N n : ℕ) (F : Type) [CommRing F] (x A A' G G' ρ : F) (b b' : ℕ → F) (L : List F) (M : ℕ), 1 ≤ s →
  ForwardDifferencesDivisible s x (s + 1) (fun ν => b ν - A - x ^ s * G) → ForwardDifferencesDivisible s x (s + 1) (fun ν => b' ν - A' - x ^ s * G') → A = ρ * A' →
  n + L.length + M ≤ N → x ^ (s * M + 1) ∣
    ((L.map fun r => Polynomial.X - Polynomial.C r).prod * (Polynomial.X - Polynomial.C ρ) ^ M).sum (fun i c => c * pr b N b' (n + i)) -
    x ^ (s * M) * A ^ n * A' ^ (N - (n + L.length + M)) * (L.map fun r => A - r * A').prod * (G - ρ * G') ^ M
section N
variable {l : ℕ} [Fact l.Prime] {C : Type} [NormedField C]
variable (E : PruferCharEmbedding l)
def HasOrderLtOne {r : ℕ} (f : PruferNode l r → ℂ_[l]) : Prop := ∃ h < (1 : ℝ), HasGrowthOrder E h f
def IsInvariantDerivativeAt (f : PruferGroup l → ℂ_[l]) (y : PruferGroup l) (z : ℂ_[l]) : Prop :=
  ∃ g : PruferGroup l → ℂ_[l], HasOrderLtOne E (fun x : PruferNode l 1 => g (x 0)) ∧ (∀ x, f x - f y = S E (x - y) * g x) ∧ g y = z
def O1 (h : ℝ) (f : PruferGroup l → ℂ_[l]) : Prop := HasGrowthOrder E h fun x : PruferNode l 1 => f (x 0)
abbrev lp := CyclotomicNodeFunctions.lp
def la (l : ℕ) : ℝ := 1 / ((l : ℝ) - 1)
def InUpperCell (d : ℕ) (x : PruferNode l 2) : Prop := 1 < sm x ∧ ⌊l * fr (x 0)⌋ + d + 1 = l ∧ ⌊l * fr (x 1)⌋ = d
def IsPowerFunction (o : Prop) (t : Fin 2 → ℂ_[l]) (f : PruferNode l 2 → ℂ_[l]) : Prop :=
  ∃ β, Rts t β ∧ ∀ x, f x = if o ∧ sm x ≠ 1 then 0 else β x
end N
section W
variable {l : ℕ} [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) {I : Type} [Fintype I]
abbrev N2 (l : ℕ) [Fact l.Prime] := PruferNode l 2 → ℂ_[l]
structure WallActionDatum (c : I → ℤ_[l]) where
  ψ : Au l → N2 l
  p : N2 l
  n : N2 l
  V : N2 l
  q : Au l → N2 l
  κ : Au l → PruferNode l 2 →+ PruferGroup l
  w : Fin 2 → N2 l
  u : I → Au l → N2 l
  ps : I → N2 l
  δ : I → I → Au l → N2 l
  pd : PeriodModuleDatum E ψ p ∧ Bd E 1 n ∧ ‖n 0‖ = 1 ∧ (∀ i, Bd E 1 (w i)) ∧ ‖w 0 0 - w 1 0‖ = 1 ∧ IsOrderOneVanishingOnSimplex E V ∧ ∃ K, ∀ σ, IsIsometryFixingField k σ → Bd E K (q σ)
  bd : ∀ σ, IsIsometryFixingField k σ → ∀ r j, Bd E 1 (u r σ) ∧ Bd E 1 (δ r j σ)
  eq : ∀ σ, IsIsometryFixingField k σ → ∀ x, chi σ * ψ σ x * ψ σ (-x) * σ (n x) * dq E σ (x 0 + x 1) = n x * dq E σ (x 0) * dq E σ (x 1) ∧
    (∀ r j, u j σ (-x) - u r σ (-x) = S E (x 0) * S E (x 1) * δ r j σ x) ∧
    (∀ i, x i = 0 → q σ x = 0 ∧ ∀ r, u r σ x = w i x - E.1 (κ σ x) / ψ σ x * σ (w i x)) ∧
    (1 < sm x → (∀ r, u r σ x = E.1 (κ σ x) / ψ σ x * σ (ps r x) - ps r x) ∧ chi σ * σ (V x) - V x =
      q σ x + ∑ r, ∑ j, zc (c r * c j) * (ps r x * n x * S E (x 0 + x 1) * δ r j σ x))
variable {E k} {c : I → ℤ_[l]} (D : WallActionDatum E k c)
def cu (l : ℕ) [Fact l.Prime] : Fin 3 → Option ℂ_[l] := ![some 0, some 1, none]
def tt (y : ℂ_[l]) : Option ℂ_[l] → Fin 2 → ℂ_[l]
  | some z => ![z / y, (1 - z) / (1 - y)]
  | none => ![1 / y, 1 / (y - 1)]
structure WallActionDatum.Pt (Y : I → Option ℂ_[l]) (r : I) (y : ℂ_[l]) (v : N2 l) (g : I → N2 l) : Prop where
  un : ‖y‖ = 1 ∧ ‖1 - y‖ = 1 ∧ ∃ (β : N2 l) (η : PruferNode l 2 →+ PruferGroup l), Rts ![y, 1 - y] β ∧ ∀ x, v x = β x * E.1 (η x)
  fx : ∀ σ, IsIsometryFixingField k σ → ∀ x, σ (v x) = E.1 (D.κ σ x) * v x ∧ ∀ j, E.1 (D.κ σ x) * σ (g j x) + D.u j σ x * D.p x = g j x
  od : (∀ j, HasGrowthOrder E 1 (v * g j)) ∧ ∀ θ, O1 E (fr θ) fun z => g r ![z, θ]
  vl : ∃ (γ : ℂ_[l]) (A : N2 l) (a : I → ℂ_[l]) (f : I → N2 l), ‖γ‖ = 1 ∧ HasGrowthOrder E 1 A ∧
    (∀ j ≠ r, ‖a j‖ = 1 ∧ IsPowerFunction (Y j = none) (tt y (Y j)) (f j)) ∧ ∀ x, (1 ≤ sm x → v x * g r x = γ) ∧
      (∀ σ, IsIsometryFixingField k σ → σ (A x) = A x) ∧ (sm x ≤ 1 → ‖g r (-x)‖ ≤ 1 ∧ ∀ j ≠ r, v (-x) * (g j (-x) - g r (-x)) = A x + a j * f j x)
def Hh (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (κ : Au l → PruferNode l 2 →+ PruferGroup l) (h : ℂ_[l]) : Prop :=
  ∀ σ, IsIsometryFixingField k σ → IsInvariantDerivativeAt E (fun z => E.1 (κ σ ![z, 0])) 0 (h - chi σ * σ h)
end W
def O2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (I : Type) [Fintype I] (c : I → ℤ_[l]) (D : WallActionDatum E k c) Y r y v g, l ≠ 2 →
  D.Pt Y r y v g → ∃ (h γ e : ℂ_[l]) (L : N2 l), Hh E k D.κ h ∧ ‖γ‖ = 1 ∧ ‖e‖ = lp l (-la l) ∧ ∀ x, 1 < sm x →
    D.ps r x * D.n x * S E (x 0 + x 1) = γ * (L x - h) * D.p (-x) * v (-x) * S E (x 0) * S E (x 1) ∧ ‖L x‖ ≤ lp l (-la l) ∧
    ∀ d : ℕ, d ≤ 1 → InUpperCell d x → ‖L x - d * e‖ ≤ lp l (1 / l - la l)
section T
variable {l : ℕ} [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l)
abbrev M2 (l : ℕ) [Fact l.Prime] := Matrix (Fin 2) (Fin 2) ℂ_[l]
variable {ι : SectionDatumSenTheory.Qb →+* ℂ_[l]}
def pv (P : Pc ι) (z : MarkedLineTower l a3) : ℂ_[l] := if h : z ∈ P.W then P.f ⟨z, h⟩ else 0
def yv (P : Pc ι) : Option ℂ_[l] := if tM l a3 ∈ P.W then some (pv P (tM l a3)) else none
variable {E} {e : PruferGroup l → SectionDatumSenTheory.Qb} (ι) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3)
def wv (x : PruferNode l 2) : ℂ_[l] := X.d (X.γ 1) (w3 x) 0 / X.d (X.γ 1) (w3 x) 1
def uh (π : TripodTowerAut l) (x : PruferNode l 2) : ℂ_[l] := U π (w3 x) 0 1 / U π (w3 x) 1 1
structure WallNormalForm (ψ : Au l → N2 l) (p : N2 l) (ρ : PruferNode l 2 → MarkedLineTower l a3) (γ : ℂ_[l]) : Prop where
  ism : (∀ y, ι (e y) = E.1 y) ∧ l ≠ 2 ∧ IsRelativeHomologyAction E e X U ∧ PeriodModuleDatum E ψ p ∧ Rts (q3 l) ρ ∧ γ = p 0 ∧ Bd E 1 (wv X) ∧ wv X 0 = 1
  vl : ∀ x, (X.W 2).1.valuation (X.ρ (w3 x) - cM l a4 (ρ x)) < 1
  ac : ∀ φ g σ (π : TripodTowerAut l) κ κ', X.Adm φ g σ → TripodAutLiesOver ι π σ → X.Act φ σ (U π) → (∀ z : MarkedLineTower l a3, g z = π z) → IsKummerCharacter₄ (fun y => cO (e y)) X.ρ φ κ' →
    IsKummerCharacter₄ e ρ π κ → ∀ x, E.1 (κ' (w3 x)) • U π (w3 x) = !![E.1 (κ x), uh U π x * ψ σ x; 0, ψ σ x] ∧
      (x 0 = 0 → uh U π x = 0) ∧ (x 1 = 0 → uh U π x = wv X x - E.1 (κ x) / ψ σ x * σ (wv X x))
  pj : ∀ (k : FinitePadicSubfield l) (j : RatFuncAlgebraicClosure₄ →+* ℂ_[l]) P, (∀ c, j (cO c) = ι c) → j xO ∈ k.1 → Per X j ![0, 1, xO] ![1, -1, 1] P →
    ∀ x, γ * P (w3 x) 1 1 = p x
def IsFixedPeriodVector (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l) (κ : Au l → PruferNode l 2 →+ PruferGroup l) (p β g a : N2 l) : Prop := HasGrowthOrder E 1 (β * g) ∧ ∀ x,
  (∀ σ, IsIsometryFixingField k σ → E.1 (κ σ x) * σ (g x) + uh U (s σ) x * p x = g x) ∧
  (sm x ≤ 1 → β (-x) * (g (-x) - if x 0 ≠ 0 ∧ x 1 = 0 then wv X (-x) * p (-x) else 0) = a x)
end T
def V1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → SectionDatumSenTheory.Qb) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (X : F4 E e) U ψ p ρ γ, WallNormalForm ι X U ψ p ρ γ →
  ∀ k s κ (P : Pc ι) (b : SectionDatumSenTheory.Qb) β, Sec ι k s → ι b ∈ k.1 → ‖ι b‖ = 1 → ‖1 - ι b‖ = 1 → (∀ z, yv P = some z → ‖ι b - z‖ = 1) →
    Rts ![ι b, 1 - ι b] β → (∀ σ, IsIsometryFixingField k σ → Kq P P (s σ) σ ∧ IsKummerCharacter₄ e ρ (s σ) (κ σ) ∧ ∀ x, σ (β x) = E.1 (κ σ x) * β x) →
  ∃ g, IsFixedPeriodVector X U k s κ p β g fun x => γ * ι b * ((ι b - 1) * pv P (ρ x / (tM l a3 - cM l a3 b)) / β x + if x = 0 then 1 else 0)
def V2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → SectionDatumSenTheory.Qb) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (X : F4 E e) U ψ p ρ γ, WallNormalForm ι X U ψ p ρ γ →
  ∀ k s κ (P : Pc ι) y, Sec ι k s → yv P = some y → ‖y‖ = 1 → ‖1 - y‖ = 1 → (∀ σ, IsIsometryFixingField k σ → Kq P P (s σ) σ ∧ IsKummerCharacter₄ e ρ (s σ) (κ σ)) →
  ∃ g, (∀ θ, O1 E (fr θ) fun z => g ![z, θ]) ∧
    IsFixedPeriodVector X U k s κ p (fun x => pv P (ρ x)) g fun x => γ * if x 0 = 0 then 1 else if x 1 = 0 then 0 else y
def V3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → SectionDatumSenTheory.Qb) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (X : F4 E e) U ψ p ρ γ, WallNormalForm ι X U ψ p ρ γ →
  ∀ (P : Pc ι) i, yv P = cu l i → ∃ Z s : N2 l, Bd E 1 Z ∧ ∀ x, s x = (if i = 2 then S E (x 0 + x 1) else 1) ∧
    (i ≠ 0 → x 0 = 0 → Z x = 0) ∧ (i ≠ 1 → x 1 = 0 → Z x = wv X x * s x) ∧ (s x ≠ 0 → ∀ π σ κ, Iso σ → TripodAutLiesOver ι π σ →
      Kq P P π σ → IsKummerCharacter₄ e ρ π κ → uh U π x = Z x / s x - E.1 (κ x) / ψ σ x * σ (Z x / s x))
end PadicSections.G.PointAndCuspSections
