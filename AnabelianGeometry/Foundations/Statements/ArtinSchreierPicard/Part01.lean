import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.PointAndCusp
import AnabelianGeometry.Foundations.Statements.SenTheory.Extensions
import AnabelianGeometry.Foundations.FundamentalGroups.PrimitiveClasses.InductiveStep
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.ProLSectionsOverRationals
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR
abbrev Qb := SectionDatumSenTheory.Qb
abbrev AbsoluteGaloisGroupRat₃ := HE.GK ℚ
section D
variable {l : ℕ} [Fact l.Prime] {E : PruferCharEmbedding l} (ι : Qb →+* ℂ_[l]) {e : PruferGroup l → Qb}
abbrev ProLSectionHom (l : ℕ) (W : Subgroup AbsoluteGaloisGroupRat₃) := W →* Fin0.TripodPairGroup ℚ l
def pi (a : Fin0.TripodPairGroup ℚ l) : TripodTowerAut l := a.1.2
def sg (s : ProLSectionHom l ⊤) (g : AbsoluteGaloisGroupRat₃) : TripodTowerAut l := pi (s ⟨g, trivial⟩)
def rs (σ : Au l) : AbsoluteGaloisGroupRat₃ := epsilon fun g : AbsoluteGaloisGroupRat₃ => ∀ c, ι (g c) = σ (ι c)
def IsOddPrimeMatrixDatum (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3) : Prop := l ≠ 2 ∧ (∀ y, ι (e y) = E.1 y) ∧ IsRelativeHomologyAction E e X U
def IsDegreeOneFrobeniusOff (S : Set (ValuationSubring ℚ)) (p : ℕ) (g : AbsoluteGaloisGroupRat₃) (u : ValuationSubring Qb) : Prop :=
  p.Prime ∧ u ≠ ⊤ ∧ HE.below u ∉ S ∧ HE.Fr p g u 1
def IsUnramifiedWithFrobeniusPoints (S : Set (ValuationSubring ℚ)) (s : ProLSectionHom l ⊤) : Prop := S.Finite ∧ Fin0.ContainsPlacesOverPrime l S ∧ Fin0.IsSectionInertiaCommuting l ⊤ S s ∧
  ∀ p g u, IsDegreeOneFrobeniusOff S p g u → ∃ V x, TwoAdicTowerPoints.LiesOverResiduePoint l u V x ∧ Fin0.PreservesValuationSubring (s ⟨g, trivial⟩) V
def SectionFixesRationalPoint (s : ProLSectionHom l ⊤) : Prop := ∃ (x : ℚ) (V : ValuationSubring (Fin0.TM ℚ l)), TwoAdicTowerPoints.LiesOverResiduePoint l ⊤ V (x : Qb) ∧ ∀ g, Fin0.PreservesValuationSubring (s g) V
def FixesPrimePowerRootsOfUnity (l : ℕ) (g : AbsoluteGaloisGroupRat₃) : Prop := ∀ (m : ℕ) (z : Qb), z ^ l ^ m = 1 → g z = z
def ActsOnConstantsAs (π : TripodTowerAut l) (g : AbsoluteGaloisGroupRat₃) : Prop := FixesLineCoordinate l a3 π ∧ ∀ c, π (cM l a3 c) = cM l a3 (g c)
def Og (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (π : TripodTowerAut l) (σ : Au l) : Prop :=
  Iso σ ∧ ∃ g, ActsOnConstantsAs π g ∧ ∀ y y', g (e y) = e y' → σ (E.1 y) = E.1 y'
def IsPrimePowerRootOfCoordinate (x : MarkedLineTower l a3) : Prop := ∃ j, x ^ l ^ j = tM l a3
def R2 (w : MarkedLineTower l a3) : Prop := ∃ m, IsPrimePowerRootOfCoordinate (1 - w ^ l ^ m)
def FixesKummerTower (π : TripodTowerAut l) : Prop := (∃ g, ActsOnConstantsAs π g ∧ FixesPrimePowerRootsOfUnity l g) ∧ ∀ x, IsPrimePowerRootOfCoordinate x → π x = x
def pl (x : PruferNode l 2) : PruferNode l 3 := ![x 0, -x 1, x 1]
def mb (j : ℕ) (y : PruferGroup l) : PruferNode l 2 := ![y, l ^ j • y]
def HoldsInfinitelyOftenAtLevels (P : PruferNode l 2 → Prop) : Prop := {j : ℕ | {y : PruferGroup l | P (mb j y)}.Infinite}.Infinite
structure Lc (E : PruferCharEmbedding l) (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : ProLSectionHom l ⊤) (P : Pc ι) (s₀ : Au l → TripodTowerAut l) (Y : NodeMatrixFamily l 3) : Prop where
  pos : tM l a3 ∈ P.W ∧ SenCyclotomicExtensions.pv P (tM l a3) ≠ 1
  sec : ∀ k, Sec ι k s₀
  kp : ∀ σ, Iso σ → Kq P P (s₀ σ) σ ∧ (∃ c ∈ Fpp l, ∀ z, s₀ σ z = c (sg s (rs ι σ) z)) ∧
    ∀ x, Y x * U (sg s (rs ι σ)) x = U (s₀ σ) x * (Y x).map σ
  one : (∀ i j, IsIwasawaFunction₂ E fun x => Y x i j) ∧ ∀ x, (Y x).det = 1 ∧ (Wall x → Y x = 1)
def HasCommonEigenvector (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : ProLSectionHom l ⊤) (x : PruferNode l 3) (P : AbsoluteGaloisGroupRat₃ → Prop) : Prop :=
  ∃ v ≠ 0, ∀ g, P g → ∃ c : ℂ_[l], U (sg s g) x *ᵥ v = c • v
def NoOpenCommonEigenvector (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : ProLSectionHom l ⊤) (x : PruferNode l 3) : Prop := ∀ W : Subgroup AbsoluteGaloisGroupRat₃, IsOpen (W : Set AbsoluteGaloisGroupRat₃) → ¬ HasCommonEigenvector U s x (· ∈ W)
def Kw {ι : Qb →+* ℂ_[l]} (P : Pc ι) (π : TripodTowerAut l) : Prop := ∀ z, π z ∈ P.W ↔ z ∈ P.W
def IsProperNonvanishing {ι : Qb →+* ℂ_[l]} (P : Pc ι) : Prop := P.W ≠ ⊤ ∧ SenCyclotomicExtensions.pv P (tM l a3) ≠ 0
structure PlaneMatrixData (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3) (ρ : PruferNode l 2 → MarkedLineTower l a3) (V : TripodTowerAut l → NodeMatrixFamily l 2) : Prop where
  roots₂ : Rts (q3 l) ρ
  eq : ∀ π σ, Og E e π σ → (∀ i j, IsIwasawaFunction₂ E fun x => V π x i j) ∧
    (∀ x, (of ![![1, 0], X.d (X.γ 1) (pl x)])ᵀ * V π x = U π (pl x) * (of ![![1, 0], X.d (X.γ 1) (pl x)])ᵀ.map σ) ∧
    (∀ π' σ', Og E e π' σ' → ∀ x, V (π * π') x = V π x * (V π' x).map σ) ∧
    ∀ κ y, IsKummerCharacter₄ e ρ π κ → ∃ b ≠ (0 : ℂ_[l]), V π ![y, 0] = b • !![E.1 (κ ![y, 0]), 0; 0, 1] ∧ (σ = 1 → b = 1)
def IsCongruentToOneMatrix (E : PruferCharEmbedding l) (A N : NodeMatrixFamily l 2) : Prop := (∀ i j, IsIwasawaFunction₂ E fun x => N x i j) ∧ ∀ x, A x = 1 + S E (x 1) • N x
def ms (E : PruferCharEmbedding l) (j i : ℕ) (f : PruferNode l 2 → ℂ_[l]) : ℂ_[l] :=
  ((l : ℂ_[l]) ^ j)⁻¹ * ∑ᶠ y ∈ {y : PruferGroup l | l ^ j • y = 0}, f ![y, 0] / E.1 y ^ i
end D
def H1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s, IsUnramifiedWithFrobeniusPoints S s → H0 fun σ => U (sg s (rs ι σ))
def OddPrimeMatrixDatumProposition : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s P s₀ Y, IsUnramifiedWithFrobeniusPoints S s → Lc ι E U s P s₀ Y →
  ∀ᶠ j in atTop, ∀ᶠ y in cofinite, NoOpenCommonEigenvector U s (pl (mb j y)) → IsProperNonvanishing P ∧ ∃ W : Subgroup AbsoluteGaloisGroupRat₃, IsOpen (W : Set AbsoluteGaloisGroupRat₃) ∧
    ∀ g ∈ W, ∀ π, ActsOnConstantsAs π g → Kw P π → Y (pl (mb j y)) * U (sg s g) (pl (mb j y)) = U π (pl (mb j y)) * Y (pl (mb j y))
section J
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k]
def CharacterJacobiSumElement (Q : ℕ) (ρ : k → ℂ_[l]) : MonoidAlgebra ℂ_[l] kˣ := -∑ᶠ u ∈ {u : kˣ | u ^ Q = u}, MonoidAlgebra.single u (ρ (1 - u))
def IsOrderLCharacter (Q : ℕ) (ρ : k → ℂ_[l]) : Prop := ρ 0 = 0 ∧ (∃ x ≠ 0, x ^ Q = x ∧ ρ x ≠ 1) ∧
  ∀ x, x ^ Q = x → (x ≠ 0 → ρ x ^ l = 1) ∧ ∀ y, y ^ Q = y → ρ (x * y) = ρ x * ρ y
def cf (Q : ℕ) (ρ : k → ℂ_[l]) (s : ℕ) (z : kˣ) : ℂ_[l] := (CharacterJacobiSumElement Q ρ ^ l ^ s).coeff z / (l : ℂ_[l]) ^ s
def IsIndexOfOneSubRoot (l p m₀ m a : ℕ) (z : k) (I : ℤ) : Prop := ∃ Z : k, Z ^ l ^ a = z ∧ (1 - Z) ^ ((p ^ l ^ a - 1) / l ^ (m₀ + a) * m) = Z ^ (m * I)
end J
def J2 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → l ≠ 2 → ∀ (f : ℕ) (ρ : k → ℂ_[l]), 0 < f → IsOrderLCharacter p ρ →
  MonoidAlgebra.mapDomain (fun u : kˣ => u ^ ((p ^ f - 1) / (p - 1))) (CharacterJacobiSumElement (p ^ f) fun x => ρ (x ^ ((p ^ f - 1) / (p - 1)))) = CharacterJacobiSumElement p ρ ^ f
def S1 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → l ≠ 2 → ∀ (m₀ m n : ℕ) (z : Fin n → k) (c : Fin n → ℤ) (ξ : k), p = l ^ (m₀ + 1) * m + 1 → ¬ l ∣ m → ξ ≠ 1 → ξ ≠ 0 →
  (∀ i, z i ^ p = z i ∧ z i ^ (l ^ m₀ * m) = ξ) → ∑ i, c i = 0 →
  (∀ a, ∃ I : Fin n → ℤ, (∀ i, IsIndexOfOneSubRoot l p (m₀ + 1) m a (z i) (I i)) ∧ (l : ℤ) ^ a ∣ ∑ i, c i * I i) → ∑ i, (c i : k) / (1 - z i) = 0
def IsContinuousOpenSection {l : ℕ} {W : Subgroup AbsoluteGaloisGroupRat₃} (s : ProLSectionHom l W) : Prop := IsOpen (W : Set AbsoluteGaloisGroupRat₃) ∧ Continuous s ∧ ∀ g, Fin0.Tpi ℚ l (s g) = g
def B1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (W : Subgroup AbsoluteGaloisGroupRat₃) (s s' : ProLSectionHom l W), l ≠ 2 → IsContinuousOpenSection s → IsContinuousOpenSection s' →
  (∀ g x, IsPrimePowerRootOfCoordinate x → pi (s g) x = pi (s' g) x) → (∀ g w, FixesKummerTower (pi (s g)) → R2 w → pi (s g) w = pi (s' g) w) →
  ∃ W' : Subgroup AbsoluteGaloisGroupRat₃, IsOpen (W' : Set AbsoluteGaloisGroupRat₃) ∧ ∀ (p : ℕ) (g : W) u V V' x x', g.1 ∈ W' → p.Prime → p ≠ l → u ≠ ⊤ → HE.Fr p g.1 u 1 →
    TwoAdicTowerPoints.LiesOverResiduePoint l u V x → TwoAdicTowerPoints.LiesOverResiduePoint l u V' x' → Fin0.PreservesValuationSubring (s g) V → Fin0.PreservesValuationSubring (s' g) V' → u.valuation (x - x') < 1
def B0 : Prop := ∀ (l : ℕ) [Fact l.Prime] S (s : ProLSectionHom l ⊤), l ≠ 2 → IsUnramifiedWithFrobeniusPoints S s → ∃ g w, FixesKummerTower (sg s g) ∧ R2 w ∧ sg s g w ≠ w
def P1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∃ ρ V, PlaneMatrixData X U ρ V ∧ ∀ π, FixesKummerTower π → ∃ N, IsCongruentToOneMatrix E (V π) N
def Z1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l), (∀ f : PruferNode l 1 → ℂ_[l], HasGrowthOrder E 0 f → {x | f x = 0}.Infinite → f = 0) ∧
  (∀ f : PruferNode l 2 → ℂ_[l], HasGrowthOrder E 0 f → HoldsInfinitelyOftenAtLevels (fun x => f x = 0) → f = 0) ∧ ∀ p q : PruferNode l 1 → ℂ_[l], HasGrowthOrder E 0 p → HasGrowthOrder E 0 q → q ≠ 0 →
    (∀ σ, Iso σ → ∀ x, σ (p x) * q x = p x * σ (q x)) → ∃ c : ℚ_[l], ∀ x, p x = algebraMap _ _ c * q x
def L3 : Prop := ∀ (F : Type) [Field F] [CharZero F] (W : Set (Matrix (Fin 2) (Fin 2) F)), (∀ A ∈ W, ∀ B ∈ W, A + B ∈ W ∧ (A * B - B * A).det = 0) →
  ∀ A ∈ W, ∀ B ∈ W, (∀ C ∈ W, !![A 0 0 - A 1 1, A 1 0, A 0 1; B 0 0 - B 1 1, B 1 0, B 0 1; C 0 0 - C 1 1, C 1 0, C 0 1].det = 0) ∧
    (A 1 0 * A 0 1 ≠ 0 → (A 1 0 * B 0 1 = A 0 1 * B 1 0 → A 1 0 * (B 0 0 - B 1 1) = (A 0 0 - A 1 1) * B 1 0) ∧
      ∀ τ ≠ 0, !![A 0 0, τ * A 0 1; A 1 0 / τ, A 1 1] ∈ W → !![A 0 0, τ ^ 2 * A 0 1; A 1 0 / τ ^ 2, A 1 1] ∈ W → τ ^ 6 = 1)
def T0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s x, IsUnramifiedWithFrobeniusPoints S s → ¬ NoOpenCommonEigenvector U s x → HasCommonEigenvector U s x (FixesPrimePowerRootsOfUnity l)
def T1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s ρ V, IsUnramifiedWithFrobeniusPoints S s → PlaneMatrixData X U ρ V → HoldsInfinitelyOftenAtLevels (fun x => HasCommonEigenvector U s (pl x) (FixesPrimePowerRootsOfUnity l)) →
  (∃ a : ℕ → MarkedLineTower l a3, a 0 = tM l a3 ∧ ∀ i, a (i + 1) ^ l = a i ∧ ∀ g, sg s g (a i) = a i) ∧ ∃ (c c' : ℚ_[l]) (η : PruferGroup l →+ PruferGroup l),
    ∀ g N y, FixesPrimePowerRootsOfUnity l g → IsCongruentToOneMatrix E (V (sg s g)) N → N ![y, 0] 0 0 - N ![y, 0] 1 1 =
      algebraMap _ _ c * E.1 (η y) * N ![y, 0] 1 0 + algebraMap _ _ c' / E.1 (η y) * N ![y, 0] 0 1
def L1 : Prop := H1 → ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S (s : ProLSectionHom l ⊤), IsUnramifiedWithFrobeniusPoints S s → ∃ s' P s₀ Y, IsUnramifiedWithFrobeniusPoints S s' ∧ (SectionFixesRationalPoint s' → SectionFixesRationalPoint s) ∧ Lc ι E U s' P s₀ Y
end PadicSections.G.ProLSectionsOverRationals
