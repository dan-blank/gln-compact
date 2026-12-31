import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.LimitOfPlaces
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.SenCyclotomicExtensions
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR
section C
variable {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) {w : ℕ}
abbrev PadicIntVector (l w : ℕ) [Fact l.Prime] := Fin w → ℤ_[l]
abbrev PadicIntMatrix (l w : ℕ) [Fact l.Prime] := Matrix (Fin w) (Fin w) ℤ_[l]
def cz (σ : Au l) : ℤ_[l] := (cyclotomicCharacter ℂ_[l] l σ : ℤ_[l]ˣ)
def IsModPrimeCoboundaryOf (b : Au l → ZMod l) (φ : Au l → Au l → ZMod l) : Prop :=
  (HoldsOnOpenSubgroup₂ fun σ => b σ = 0) ∧ ∀ σ τ, IsIsometryFixingField k σ → IsIsometryFixingField k τ → b (σ * τ) = b σ + b τ + φ σ τ
def IsContinuousMatrixCocycle₃ (A : Au l → PadicIntMatrix l w) (c : Au l → PadicIntVector l w) : Prop :=
  (∀ σ τ, IsIsometryFixingField k σ → IsIsometryFixingField k τ → c (σ * τ) = c σ + A σ *ᵥ c τ) ∧ ∀ ε > (0 : ℝ), HoldsOnOpenSubgroup₂ fun σ => ‖c σ‖ ≤ ε
def Sv (A : Au l → PadicIntMatrix l w) (c : Au l → PadicIntVector l w) : Prop := ∃ v : Fin w → ℂ_[l],
  HoldsOnOpenSubgroup₂ fun σ => (fun i => zc (c σ i)) = (A σ).map zc *ᵥ (fun i => σ (v i)) - v
def IsCyclicPrimeDegreeExtension₂ (K : FinitePadicSubfield l) (η : Au l → ZMod l) (τ : Au l) : Prop :=
  IsModPrimeCoboundaryOf k η 0 ∧ k.1 ≤ K.1 ∧ IsIsometryFixingField k τ ∧ η τ = 1 ∧ ∀ σ, IsIsometryFixingField k σ → (η σ = 0 ↔ IsIsometryFixingField K σ)
def IsPadicExponential (ex : ℂ_[l] → ℂ_[l]) : Prop := ∀ x, ‖x‖ ≤ ((l : ℝ) ^ 2)⁻¹ → ‖ex x - 1 - x‖ ≤ ‖x‖ ^ 2 ∧ (∀ σ : Au l, Iso σ → σ (ex x) = ex (σ x)) ∧
  (∀ y, ‖y‖ ≤ ((l : ℝ) ^ 2)⁻¹ → ex (x + y) = ex x * ex y) ∧ ∃ y, ‖y‖ ≤ ‖x‖ ∧ ex y = 1 + x
end C
section F
variable {l : ℕ} [Fact l.Prime] (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) {L : Type} [Field L] [Algebra SectionDatumSenTheory.Qb L]
abbrev Pt (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] := B.HPlace SectionDatumSenTheory.Qb L
abbrev CurveDivisor (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] := B.HDiv SectionDatumSenTheory.Qb L
def v0 (a : Pt L) (f : L) : SectionDatumSenTheory.Qb := epsilon fun c => a.1.valuation (f - algebraMap SectionDatumSenTheory.Qb L c) < 1
def vl (a : Pt L) (f : L) : ℂ_[l] := ι (v0 a f)
def ce (a : Pt L) (f : L) : L := f - algebraMap SectionDatumSenTheory.Qb L (v0 a f)
def ev (f : L) (D : CurveDivisor L) : ℂ_[l] := D.prod fun z m => vl ι z f ^ m
def IsDivisorOfFunction (f : L) (D : CurveDivisor L) : Prop := f ≠ 0 ∧ B.IsDivOf SectionDatumSenTheory.Qb L f D
def IsFermatFunctionField (n : ℕ) (u v : L) : Prop := B.IsFunField SectionDatumSenTheory.Qb L ∧ u ^ n + v ^ n = 1 ∧ Transcendental SectionDatumSenTheory.Qb u ∧ IntermediateField.adjoin SectionDatumSenTheory.Qb {u, v} = ⊤
variable (n : ℕ) (u v : L)
def MemOpenDiscOfRadius (R : ℝ) (a : Pt L) : Prop := u ∈ a.1 ∧ ‖vl ι a u‖ < R
def ds (a z : Pt L) : ℝ := max ‖vl ι a u - vl ι z u‖ ‖vl ι a v - vl ι z v‖
def ka (a : Pt L) : L := (∑ i ∈ Finset.range n, v ^ i * algebraMap SectionDatumSenTheory.Qb L (v0 a v) ^ (n - 1 - i)) / ce a u
def rp (a a' : Pt L) : L := 1 - ka n u v a / algebraMap SectionDatumSenTheory.Qb L (v0 a' (ka n u v a))
def PairFunctionValueInDisc (R : ℝ) (a a' : Pt L) (D : CurveDivisor L) : ℂ_[l] := ev ι (rp n u v a a') (D.filter (MemOpenDiscOfRadius ι u R))
def InCoordinateDisc (η η' : ℝ) (a z : Pt L) : Prop := u ∈ z.1 ∧ ‖vl ι a u - vl ι z u‖ ≤ η ∧ ‖vl ι a v - vl ι z v‖ ≤ η'
def cu (b : Bool) : L := if b then u⁻¹ else u
def cv (b : Bool) : L := if b then -v / u else v
def rb (l : ℕ) (b : Bool) : ℝ := (l : ℝ) ^ (if b then √2 - 1 else 1 - √2)
abbrev ChartPointPair (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] := Bool × Pt L × Pt L
def IsClosePointPair (δ : ℝ) (p : ChartPointPair L) : Prop := p.2.1 ≠ p.2.2 ∧ MemOpenDiscOfRadius ι (cu u p.1) (rb l p.1) p.2.1 ∧ MemOpenDiscOfRadius ι (cu u p.1) (rb l p.1) p.2.2 ∧
  ds ι (cu u p.1) (cv u v p.1) p.2.1 p.2.2 ≤ δ
def PointPairDivisorValue (p : ChartPointPair L) (D : CurveDivisor L) : ℂ_[l] := PairFunctionValueInDisc ι n (cu u p.1) (cv u v p.1) (rb l p.1) p.2.1 p.2.2 D
def bd (π : ChartPointPair L →₀ ℤ) : CurveDivisor L := π.sum fun p m => Finsupp.single p.2.2 m - Finsupp.single p.2.1 m
def IsSufficientlySmallDistance (δ : ℝ) : Prop := 0 < δ ∧ (∀ p D, IsClosePointPair ι u v δ p → D p.2.1 = 0 → D p.2.2 = 0 → PointPairDivisorValue ι n u v p D ≠ 0) ∧ (∀ p φ D, IsClosePointPair ι u v δ p → IsDivisorOfFunction φ D → D p.2.1 = 0 → D p.2.2 = 0 →
    ‖vl ι p.2.2 φ / vl ι p.2.1 φ / PointPairDivisorValue ι n u v p D - 1‖ ≤ ((l : ℝ) ^ 2)⁻¹) ∧
  ∀ (π : ChartPointPair L →₀ ℤ) h (D : CurveDivisor L), (∀ p ∈ π.support, IsClosePointPair ι u v δ p ∧ D p.2.1 = 0 ∧ D p.2.2 = 0) → IsDivisorOfFunction h (bd π) → D.deg = 0 →
    ‖ev ι h D / (π.prod fun p m => PointPairDivisorValue ι n u v p D ^ m) - 1‖ ≤ ((l : ℝ) ^ 2)⁻¹
end F
def Br : Prop := ∀ (l N : ℕ) [Fact l.Prime] (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (u v : L), IsFermatFunctionField (l ^ N) u v →
  ∃ η₀ > (0 : ℝ), ∀ a, MemOpenDiscOfRadius ι u l a → 1 ≤ ‖vl ι a v‖ → (∀ x, ‖vl ι a u - ι x‖ ≤ η₀ → ∃! z, InCoordinateDisc ι u v η₀ ((l : ℝ) ^ 2)⁻¹ a z ∧ v0 z u = x) ∧
    ∀ ε > (0 : ℝ), ∃ Q : Polynomial SectionDatumSenTheory.Qb, ∀ z, InCoordinateDisc ι u v η₀ ((l : ℝ) ^ 2)⁻¹ a z → ‖vl ι z v - ι (Q.eval (v0 z u))‖ ≤ ε
def S0 : Prop := ∀ (l N : ℕ) [Fact l.Prime] (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (u v : L), l ≠ 2 → IsFermatFunctionField (l ^ N) u v →
  ∃ δ, IsSufficientlySmallDistance ι (l ^ N) u v δ
structure FermatCurveSectionDatum (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] where
  E : PruferCharEmbedding l
  ι : SectionDatumSenTheory.Qb →+* ℂ_[l]
  ρ : PruferNode l 2 → MarkedLineTower l a3
  N : ℕ
  k : FinitePadicSubfield l
  s : Au l → TripodTowerAut l
  j : L →+* MarkedLineTower l a3
  sL : Au l → B.ConstantPreservingAut₃ SectionDatumSenTheory.Qb L
  u : L
  v : L
  w : ℕ
  m : MarkedLineGaloisGroup l a3 → PadicIntVector l w
  A : Au l → PadicIntMatrix l w
  sec : l ≠ 2 ∧ 1 ≤ N ∧ Rts (q3 l) ρ ∧ Sec ι k s ∧ IsTowerLayer₄ k s (LevelFixingSubgroup ρ N) j sL ∧ IsFermatFunctionField (l ^ N) u v ∧ j u ^ l ^ N = tM l a3
  tb : IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ N) m ∧ (∀ t, ∃ g ∈ LevelFixingSubgroup ρ N, m g = t) ∧
    (∀ r (n : MarkedLineGaloisGroup l a3 → ZMod (l ^ r)), IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ N) n → ∃ a, ∀ g ∈ LevelFixingSubgroup ρ N, n g = PadicInt.toZModPow r (a ⬝ᵥ m g)) ∧
    ∀ n : MarkedLineGaloisGroup l a3 → ℂ_[l], IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ N) n → ∃ a : Fin w → ℂ_[l], ∀ g ∈ LevelFixingSubgroup ρ N, n g = ∑ i, a i * zc (m g i)
  act : (∀ σ, IsIsometryFixingField k σ → (∀ τ, IsIsometryFixingField k τ → A (σ * τ) = A σ * A τ) ∧ ∀ f ∈ LevelFixingSubgroup ρ N, ∀ f', twIsConj (s σ) f f' → m f' = A σ *ᵥ m f) ∧
    ∀ ε > (0 : ℝ), HoldsOnOpenSubgroup₂ fun σ => ∀ i i', ‖(A σ - 1) i i'‖ ≤ ε
section X
variable {l : ℕ} [Fact l.Prime] {L : Type} [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L)
def ez (E : PruferCharEmbedding l) (r : ℕ) (c : ℤ_[l]) : ℂ_[l] := E.1 (l • epsilon fun y : PruferGroup l => fr y * (l : ℝ) ^ (r + 1) = 1) ^ c.appr r
def pv {ι : SectionDatumSenTheory.Qb →+* ℂ_[l]} (P : Pc ι) (y : MarkedLineTower l a3) : ℂ_[l] := if h : y ∈ P.W then P.f ⟨y, h⟩ else 0
def LiesBelowPlace (P : Pc X.ι) (a : Pt L) : Prop := ∀ z, z ∈ a.1 ↔ X.j z ∈ P.W
def Kf (a : PadicIntVector l X.w) (r : ℕ) (y : MarkedLineTower l a3) (f : L) (D : CurveDivisor L) : Prop := X.j f = y ^ l ^ r ∧ IsDivisorOfFunction f (l ^ r • D) ∧
  ∀ g ∈ LevelFixingSubgroup X.ρ X.N, ∃ c, X.ι c = ez X.E r (a ⬝ᵥ X.m g) ∧ cM l a3 c * g y = y
def Up (k' : FinitePadicSubfield l) : Prop := X.k.1 ≤ k'.1 ∧ ∀ σ, IsIsometryFixingField k' σ → (X.sL σ).σ X.u = X.u ∧ (X.sL σ).σ X.v = X.v
def IsStableDivisorClass (k' : FinitePadicSubfield l) (Z : CurveDivisor L) (c : Au l → PadicIntVector l X.w) : Prop := ∃ (M : ℕ) (n : Fin M → ℤ) (P : Fin M → Pc X.ι) (V : Fin M → Pt L) (w : _) (g : _),
  Cyc X.ι k' X.s (LevelFixingSubgroup X.ρ X.N) n P w g ∧ (∀ i, LiesBelowPlace X (P i) (V i)) ∧ Z = ∑ i, Finsupp.single (V i) (n i) ∧
  ∀ σ, c σ = ∑ i, n i • X.m (g σ i)
def dP (σ : Au l) (E : B.Pic SectionDatumSenTheory.Qb L) : B.Pic SectionDatumSenTheory.Qb L := E - B.Pic.push (X.sL σ) E
structure IsPicardTorsionPairingDatum (pc : ℕ → PadicIntVector l X.w →+ B.Pic SectionDatumSenTheory.Qb L) (J : PadicIntMatrix l X.w) : Prop where
  ker : ∀ r t, pc r t = 0 ↔ ∀ i, (l : ℤ_[l]) ^ r ∣ t i
  lev : ∀ r t, l • pc (r + 1) t = pc r t
  eqv : IsUnit J ∧ ∀ σ, IsIsometryFixingField X.k σ → (X.A σ)ᵀ * J * X.A σ = cz σ • J ∧ ∀ r t, B.Pic.push (X.sL σ) (pc r t) = pc r (X.A σ *ᵥ t)
  cyc : ∀ (k' : FinitePadicSubfield l) Z c r (E : B.Pic SectionDatumSenTheory.Qb L), X.k.1 ≤ k'.1 → IsStableDivisorClass X k' Z c → l ^ r • E = (Z : B.Pic SectionDatumSenTheory.Qb L) →
    ∃ t, ∀ σ, IsIsometryFixingField k' σ → dP X σ E = pc r (c σ + X.A σ *ᵥ t - t)
def IsExponentialOfPointPair (ex : ℂ_[l] → ℂ_[l]) (p : ChartPointPair L) (Λ : Fin X.w → ℂ_[l]) : Prop := ‖Λ‖ ≤ ((l : ℝ) ^ 2)⁻¹ ∧
  ∀ a r y f D, Kf X a r y f D → D p.2.1 = 0 → D p.2.2 = 0 → ‖vl X.ι p.2.2 f / vl X.ι p.2.1 f / PointPairDivisorValue X.ι (l ^ X.N) X.u X.v p D ^ l ^ r -
    ex (∑ i, zc (a i) * Λ i)‖ ≤ ((l : ℝ) ^ (r + 2))⁻¹
def IsCompatibleRootApproximation (p : ChartPointPair L) (P P' : Pc X.ι) (a : PadicIntVector l X.w) (x : ℕ → ℂ_[l]) : Prop := (∀ r, x (r + 1) ^ l = x r) ∧
  ∀ r y f D, Kf X a r y f D → D p.2.1 = 0 → D p.2.2 = 0 →
    ‖x r * PointPairDivisorValue X.ι (l ^ X.N) X.u X.v p D * pv P y / pv P' y - 1‖ ≤ ((l : ℝ) ^ 2)⁻¹
end X
def U1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ ex δ p, IsPadicExponential ex → IsSufficientlySmallDistance X.ι (l ^ X.N) X.u X.v δ → IsClosePointPair X.ι X.u X.v δ p →
  (∃! Λ, IsExponentialOfPointPair X ex p Λ) ∧ ∀ Λ P P' a, IsExponentialOfPointPair X ex p Λ → LiesBelowPlace X P p.2.1 → LiesBelowPlace X P' p.2.2 →
    (∃! x, IsCompatibleRootApproximation X p P P' a x) ∧ ∀ x, IsCompatibleRootApproximation X p P P' a x → x 0 = ex (∑ i, zc (a i) * Λ i)
def T0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ t, (HoldsOnOpenSubgroup₂ fun σ => X.A σ *ᵥ t = t) → t = 0
def B0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L), ∀ pc J c r, IsPicardTorsionPairingDatum X pc J → DiffersBySplitClassAtAllLevels X.ι X.k X.ρ X.s → IsContinuousMatrixCocycle₃ X.k X.A c → Sv X.A c →
  ∃ E : CurveDivisor L, E.deg = 0 ∧ ∀ σ, IsIsometryFixingField X.k σ → dP X σ E = pc r (c σ)
end PadicSections.G.SenCyclotomicExtensions
