import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Nodes
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs
noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory
open PadicSections.G.HR
abbrev Qb := AlgebraicClosure ℚ
abbrev RatFuncAlgebraicClosure₄ := AlgebraicClosure (RatFunc Qb)
abbrev PuncturedLineTowerPlace {F : Type} [Field F] (l : ℕ) {n : ℕ} (a : Fin n → Option F) :=
  towerPlace F (RatFunc F) (AlgebraicClosure (RatFunc F)) l (ptS a)
def a3 : Fin 3 → Option Qb := ![some 0, some 1, none]
def xO : RatFuncAlgebraicClosure₄ := algebraMap (RatFunc Qb) RatFuncAlgebraicClosure₄ RatFunc.X
def a4 : Fin 4 → Option RatFuncAlgebraicClosure₄ := ![some 0, some 1, none, some xO]
def q3 (l : ℕ) : Fin 2 → MarkedLineTower l a3 := ![tM l a3, 1 - tM l a3]
def q4 (l : ℕ) : Fin 3 → MarkedLineTower l a4 := ![tM l a4, 1 - tM l a4, tM l a4 - cM l a4 xO]
def cO : Qb →+* RatFuncAlgebraicClosure₄ := (algebraMap (RatFunc Qb) RatFuncAlgebraicClosure₄).comp (algebraMap Qb (RatFunc Qb))
section D
variable {l : ℕ} [Fact l.Prime] (E : PruferCharEmbedding l) {F : Type} [Field F] {n r s : ℕ} {a : Fin n → Option F}
def Rts {M : Type} [Field M] (q : Fin r → M) (ρ : PruferNode l r → M) : Prop := ∃ w : Fin r → ℕ → M,
  (∀ j m, w j 0 = q j ∧ w j (m + 1) ^ l = w j m) ∧
  ∀ x m (i : Fin r → ℕ), (∀ j, fr (x j) * (l : ℝ) ^ m = i j) → ρ x = ∏ j, w j m ^ i j
def IsKummerCharacter₄ (e : PruferGroup l → F) (ρ : PruferNode l r → MarkedLineTower l a) (φ : MarkedLineTower l a → MarkedLineTower l a) (κ : PruferNode l r →+ PruferGroup l) : Prop :=
  ∀ x, φ (ρ x) = cM l a (e (κ x)) * ρ x
structure FoxCrossedHom (e : PruferGroup l → F) (q : Fin r → MarkedLineTower l a) (b : Fin s → Fin r) where
  ρ : PruferNode l r → MarkedLineTower l a
  κ : MarkedLineGaloisGroup l a → PruferNode l r →+ PruferGroup l
  Wi : PuncturedLineTowerPlace l a
  W : Fin r → PuncturedLineTowerPlace l a
  γ : Fin r → MarkedLineGaloisGroup l a
  d : MarkedLineGaloisGroup l a → PruferNode l r → Fin s → ℂ_[l]
  rootsAndKummerCharacter : Rts q ρ ∧ ∀ g : MarkedLineGaloisGroup l a, IsKummerCharacter₄ e ρ g (κ g)
  ovr : tM l a ∉ Wi.1 ∧ ∀ j, (W j).1.valuation (q j) < 1 ∧ γ j ∈ twStab (W j) ∧ ∀ x, κ (γ j) x = -x j
  isR : ∀ g i, IsIwasawaFunction₂ E fun x => d g x i
  crossedHomMul₂ : ∀ g h x, d (g * h) x = d g x + E.1 (-κ g x) • d h x
  cnt : ∀ x, Continuous fun g => d g x
  nrm : (∀ g ∈ twStab Wi, d g = 0) ∧ ∀ i x, d (γ (b i)) x = Pi.single i 1
variable {E} {e : PruferGroup l → F} {q : Fin r → MarkedLineTower l a} {b : Fin s → Fin r}
def FoxCrossedHom.Adm (X : FoxCrossedHom E e q b) (φ : MarkedLineTower l a ≃+* MarkedLineTower l a) (g : F ≃+* F) (σ : Au l) : Prop :=
  FixesLineCoordinate l a φ ∧ (∀ j, φ (q j) = q j) ∧ (∀ z, φ z ∈ X.Wi.1 ↔ z ∈ X.Wi.1) ∧ (∀ c, φ (cM l a c) = cM l a (g c)) ∧
  Iso σ ∧ ∀ y y', g (e y) = e y' → σ (E.1 y) = E.1 y'
def FoxCrossedHom.Act (X : FoxCrossedHom E e q b) (φ : MarkedLineTower l a ≃+* MarkedLineTower l a) (σ : Au l) (U : PruferNode l r → Matrix (Fin s) (Fin s) ℂ_[l]) : Prop :=
  ∀ f f' : MarkedLineGaloisGroup l a, twIsConj φ f f' → ∀ x, X.d f' x = chi σ • U x *ᵥ fun i => σ (X.d f x i)
end D
section T
variable {l : ℕ} [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (k : FinitePadicSubfield l)
abbrev TripodTowerAut (l : ℕ) := MarkedLineTower l a3 ≃+* MarkedLineTower l a3
abbrev F3 := FoxCrossedHom E e (q3 l) ![0]
abbrev F4 := FoxCrossedHom E (fun y => cO (e y)) (q4 l) ![2, 0]
def IsRelativeHomologyAction (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3) : Prop := ∀ φ g σ (π : TripodTowerAut l), X.Adm φ g σ →
  (∀ y, φ (X.ρ ![y, 0, 0]) = X.ρ ![y, 0, 0]) → (∀ z : MarkedLineTower l a3, g z = π z) → X.Act φ σ (U π)
def TripodAutLiesOver (π : TripodTowerAut l) (σ : Au l) : Prop :=
  FixesLineCoordinate l a3 π ∧ ∀ c, ∃ c', π (cM l a3 c) = cM l a3 c' ∧ ι c' = σ (ι c)
def Sec (s : Au l → TripodTowerAut l) : Prop := (∀ σ, IsIsometryFixingField k σ → TripodAutLiesOver ι (s σ) σ ∧ ∀ τ, IsIsometryFixingField k τ → s (σ * τ) = s σ * s τ) ∧
  ∀ z, HoldsOnOpenSubgroup₂ fun σ => s σ z = z
def Val (κ : Au l → PruferNode l 2 →+ PruferGroup l) (A B : PruferGroup l →+ PruferGroup l) : Prop := ∃ N : ℕ, 0 < N ∧ ∀ x, ∃ (c : ℂ_[l]) (z : ℤ),
  ‖c‖ = (l : ℝ) ^ (-((z + fr (A (x 0) + B (x 1))) / N)) ∧ ∀ σ, IsIsometryFixingField k σ → σ c = E.1 (κ σ x) * c
def Fpp (l : ℕ) : Subgroup (MarkedLineGaloisGroup l a3) :=
  ⁅(commutator (MarkedLineGaloisGroup l a3)).topologicalClosure, (commutator (MarkedLineGaloisGroup l a3)).topologicalClosure⁆.topologicalClosure
end T
section G
variable {l : ℕ} [Fact l.Prime] {F : Type} [Field F] {n r s : ℕ} {a : Fin n → Option F}
def Gen (W : PuncturedLineTowerPlace l a) (γ : MarkedLineGaloisGroup l a) : Prop := (Subgroup.zpowers γ).topologicalClosure = twStab W
structure IsTowerOverLine (e : PruferGroup l → F) (q : Fin r → MarkedLineTower l a) (b : Fin s → Fin r) : Prop where
  cl : IsAlgClosed F ∧ CharZero F ∧ Function.Injective e ∧ ∀ y y', e (y + y') = e y * e y' ∧ e y ≠ 0
  pt : PtNorm a ∧ n = r + 1 ∧ r = s + 1 ∧ 1 ≤ s ∧ Function.Injective b ∧
    ∃ p u : Fin r → F, Function.Injective p ∧ ∀ j, some (p j) ∈ Set.range a ∧ u j ≠ 0 ∧
      q j = cM l a (u j) * (tM l a - cM l a (p j))
  fre : CgFree l (MarkedLineGaloisGroup l a) r
end G
def F1 : Prop := ∀ (l n r s : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (F : Type) [Field F] (a : Fin n → Option F) (e : PruferGroup l → F)
    (q : Fin r → MarkedLineTower l a) (b : Fin s → Fin r), IsTowerOverLine e q b → ∀ ρ : PruferNode l r → MarkedLineTower l a, Rts q ρ →
  (∀ φ : MarkedLineTower l a ≃+* MarkedLineTower l a, (∀ j, φ (q j) = q j) → ∃! κ, IsKummerCharacter₄ e ρ φ κ) ∧
  (∀ (W : PuncturedLineTowerPlace l a) (η : PruferGroup l →+ PruferGroup l), (∀ j, W.1.valuation (q j) < 1 → ∃! g : MarkedLineGaloisGroup l a, g ∈ twStab W ∧ ∃ κ, IsKummerCharacter₄ e ρ g κ ∧ ∀ x, κ x = η (x j)) ∧
    (tM l a ∉ W.1 → ∃! g : MarkedLineGaloisGroup l a, g ∈ twStab W ∧ ∃ κ, IsKummerCharacter₄ e ρ g κ ∧ ∀ x, κ x = η (∑ j, x j))) ∧
  ∀ (γ : Fin s → MarkedLineGaloisGroup l a) (ω : MarkedLineGaloisGroup l a), (∀ i, ∃ κ, IsKummerCharacter₄ e ρ (γ i) κ ∧ ∀ x, κ x = -x (b i)) →
    (∃ κ, IsKummerCharacter₄ e ρ ω κ ∧ ∀ x, κ x = ∑ j, x j) → CgFreeOn l (Fin.cons ω γ : Fin (s + 1) → MarkedLineGaloisGroup l a)
def F2 : Prop := ∀ (l r s N : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (γ : Fin s → G) (A : Fin s → PruferNode l r → Matrix (Fin N) (Fin N) ℂ_[l]), CgFreeOn l γ →
    (∀ i j j', IsIwasawaFunction₂ E (fun x => A i x j j') ∧ (j' ≤ j → (A i 0 - 1) j j' = 0)) →
  ∃ Φ : G → PruferNode l r → Matrix (Fin N) (Fin N) ℂ_[l], (∀ i, Φ (γ i) = A i) ∧ (∀ g h, Φ (g * h) = Φ g * Φ h) ∧ Φ 1 = 1 ∧
    (∀ g j j', IsIwasawaFunction₂ E fun x => Φ g x j j') ∧ ∀ x, Continuous fun g => Φ g x
def F8 : Prop := ∀ (l : ℕ) [Fact l.Prime] (p p' : RatFuncAlgebraicClosure₄), p ≠ p' → some p ∈ Set.range a4 → some p' ∈ Set.range a4 →
  ∃ j : MarkedLineTower l a3 →+* MarkedLineTower l a4, (∀ c, j (cM l a3 c) = cM l a4 (cO c)) ∧
    j (tM l a3) * cM l a4 (p' - p) = tM l a4 - cM l a4 p ∧
    ∀ φ : MarkedLineTower l a4 ≃+* MarkedLineTower l a4, φ (j (tM l a3)) = j (tM l a3) → ∃ φ₀ : TripodTowerAut l, ∀ z, φ (j z) = j (φ₀ z)
def Kv : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (κ : Au l → PruferNode l 2 →+ PruferGroup l),
  (∀ σ τ, IsIsometryFixingField k σ → IsIsometryFixingField k τ → ∀ x, E.1 (κ (σ * τ) x) = E.1 (κ σ x) * σ (E.1 (κ τ x))) →
  (∀ x, HoldsOnOpenSubgroup₂ fun σ => κ σ x = 0) → ∃ A B, Val E k κ A B
def F9 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) → ∀ (X : F4 E e) U, IsRelativeHomologyAction E e X U →
  ∀ c ∈ Fpp l, (∀ x, Wall x → U c.toRingEquiv x = 1) ∧ (∀ x, (U c.toRingEquiv x).det = 1) ∧
    ∃ g, IsIwasawaFunction₂ E g ∧ ∀ x, U c.toRingEquiv x 1 0 = S E (x 2) ^ 2 * g x
end PadicSections.G.SectionDatumSenTheory
