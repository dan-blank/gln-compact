import AnabelianGeometry.Foundations.Families.FrobeniusCounts.FiniteData
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.HyperbolicCurves
noncomputable section
open Classical
namespace PadicSections.G.FrobeniusCount
section
open PadicSections.B
section Cv
variable {k F : Type} [Field k] [Field F] [Algebra k F]
def pc (y : HPlace k F) : Pic k F := QuotientAddGroup.mk (Finsupp.single y 1)
def Cor (u : Pic k F →+ Pic k F) : Prop :=
  ∃ (r : ℕ) (E : Fin r → Type) (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra k (E i)), (∀ i, IsFunField k (E i)) ∧
    ∃ (a b : ∀ i, F →ₐ[k] E i) (c : Fin r → ℤ), ∀ (D : HDiv k F) (D' : ∀ i, HDiv k (E i)) (D'' : Fin r → HDiv k F),
      (∀ i, ZarhinThetaJacobians.IsDivisorPullback₂ (a i) D (D' i) ∧ ZarhinThetaJacobians.IsDivisorPushforward (b i) (D' i) (D'' i)) →
        u (QuotientAddGroup.mk D) = QuotientAddGroup.mk (∑ i, c i • D'' i)
structure PicardQuotientWithFrobenius (s : ConstantPreservingAut₃ k F) where
  B : Type
  [ag : AddCommGroup B]
  π : Pic k F →+ B
  S : AddMonoid.End B
  u : Pic k F →+ Pic k F
  y₀ : HPlace k F
  on : Function.Surjective π
  cor : Cor u
  fx : HPlace.push s y₀ = y₀
  ker : π.ker = (((DegreeZeroDivisors k F).map (QuotientAddGroup.mk' (Prin k F))).map u) ⊔ AddSubgroup.zmultiples (pc y₀)
  eqv : ∀ x, π (Pic.push s x) = S (π x)
attribute [instance] PicardQuotientWithFrobenius.ag
def PicardQuotientWithFrobenius.om {s : ConstantPreservingAut₃ k F} (T : PicardQuotientWithFrobenius s) : FrobeniusPointsOverGroup := ⟨HPlace k F, HPlace.push s, T.B, T.S, fun y => T.π (pc y)⟩
end Cv
end
end PadicSections.G.FrobeniusCount
namespace PadicSections.G.FrobeniusCount
open PadicSections.B PadicSections.G.Mv Filter
structure T3 (k : Type) [Field k] where
  T : Type
  T' : Type
  [fT : Field T]
  [fT' : Field T']
  [iT : Algebra k T]
  [iT' : Algebra k T']
  G : Type
  [gP : Group G]
  d : G →* Multiplicative ℤ
  ρ : G →* RingAut T
  ρ' : G →* RingAut T'
attribute [instance] T3.fT T3.fT' T3.iT T3.iT' T3.gP
section
variable {k X G : Type} [Field k] [Field X] [Algebra k X] [Group G] (d : G →* Multiplicative ℤ) (ρ : G →* RingAut X)
def IsGeometricLevel₂ (N : Subgroup G) : Prop := ∃ J : Finset X, N = d.ker ⊓ ⨅ x ∈ J, (MulAction.stabilizer (RingAut X) x).comap ρ
variable (k) in
def IsUnramifiedTowerWithDegrees (q : ℕ) (Sg : Set ℕ) : Prop :=
  (∀ g (n : ℕ) (c : k), d g = Multiplicative.ofAdd (n : ℤ) → ρ g (algebraMap k X c) = algebraMap k X c ^ q ^ n) ∧
  (∀ g x, ∃ m, 0 < m ∧ ρ (g ^ m) x = x) ∧ ∀ N, IsGeometricLevel₂ d ρ N → IsFunField k (fx k ρ N) ∧ N.relIndex d.ker ≠ 0 ∧
    (∀ r, r.Prime → r ∣ N.normalCore.relIndex d.ker → r ∈ Sg) ∧ IsGeometricLevel₂ d ρ N.normalCore ∧
    ∀ g ∈ d.ker ⊓ Subgroup.normalizer (N : Set G), ∀ s V, IsRestrictedAction ρ g (fx k ρ N) s → HPlace.push s V = V → g ∈ N
variable (k) in
def IsClosedUnderUnramifiedKummer (Sg : Set ℕ) : Prop := ∀ l ∈ Sg, ∀ N, IsGeometricLevel₂ d ρ N → ∀ (f : fx k ρ N) (D : HDiv k (fx k ρ N)), f ≠ 0 →
  IsDivOf k (fx k ρ N) f (l • D) → ∃ y : X, y ^ l = (f : X)
end
def TorsionPrimeTo (A : Type) [AddCommGroup A] (Sg : Set ℕ) : AddSubgroup A :=
  AddSubgroup.closure {x | ∃ a : ℕ, 0 < a ∧ (∀ r ∈ Sg, ¬ r ∣ a) ∧ a • x = 0}
def Kb (p : ℕ) (k : Type) [Field k] : Prop := p.Prime ∧ CharP k p ∧ IsAlgClosed k ∧ ∀ c : k, ∃ m, 0 < m ∧ c ^ p ^ m = c
namespace T3
variable {k : Type} [Field k] (A : T3 k)
abbrev X (N : Subgroup A.G) := fx k A.ρ N
abbrev Y (N : Subgroup A.G) := fx k A.ρ' N
def IsBasicTowerPair (p a : ℕ) (Sg : Set ℕ) (g g' : ℕ) : Prop := Kb p k ∧ 0 < a ∧ (∀ l ∈ Sg, l.Prime ∧ l ≠ p ∧ l ≠ 2) ∧ Sg.Nonempty ∧
  Function.Surjective A.d ∧ IsUnramifiedTowerWithDegrees k A.d A.ρ (p ^ a) Sg ∧ IsUnramifiedTowerWithDegrees k A.d A.ρ' (p ^ a) Sg ∧ IsClosedUnderUnramifiedKummer k A.d A.ρ' Sg ∧
  (∀ N, IsGeometricLevel₂ A.d A.ρ N ↔ IsGeometricLevel₂ A.d A.ρ' N) ∧ IsGenus k (A.X A.d.ker) g ∧ IsGenus k (A.Y A.d.ker) g' ∧ 2 ≤ g'
def IsAmpleTowerPair (p a : ℕ) (Sg : Set ℕ) (g g' : ℕ) : Prop := A.IsBasicTowerPair p a Sg g g' ∧ IsAmplePrimeSet p Sg
def IsOpenLevelSubgroup₂ (P : Subgroup A.G) : Prop := IsGeometricLevel₂ A.d A.ρ' (P ⊓ A.d.ker) ∧ ¬ P ≤ A.d.ker
abbrev PicardMapModTorsion (Sg : Set ℕ) := ∀ N, Pic k (A.X N) →+ Pic k (A.Y N) ⧸ TorsionPrimeTo (Pic k (A.Y N)) Sg
def Fr {X : Type} [Field X] [Algebra k X] (ρ : A.G →* RingAut X) (N N₁ : Subgroup A.G) (g : A.G) (i : ℕ) (ν : A.G) (V : HPlace k (fx k ρ N)) : Prop :=
  ∃ (h : fx k ρ N ≤ fx k ρ N₁) (W : HPlace k (fx k ρ N₁)) (s t : ConstantPreservingAut₃ k (fx k ρ N₁)), IsRestrictedAction ρ (g ^ i) _ s ∧ IsRestrictedAction ρ ν _ t ∧
    HPlace.push s W = HPlace.push t W ∧ W.1.comap (IntermediateField.inclusion h).toRingHom = V.1
end T3
def D0 : Prop := ∀ (k : Type) [Field k] (A : T3 k) p a Sg (g g' : ℕ), A.IsAmpleTowerPair p a Sg g g' → g = g' ∨
  ∃ (B : T3 k) (b h h' : ℕ) (j : B.G →* A.G) (ι : B.T →ₐ[k] A.T) (ι' : B.T' ≃ₐ[k] A.T'), B.IsAmpleTowerPair p b Sg h h' ∧ A.IsOpenLevelSubgroup₂ j.range ∧
    (∀ γ x, ι (B.ρ γ x) = A.ρ (j γ) (ι x)) ∧ (∀ γ x, ι' (B.ρ' γ x) = A.ρ' (j γ) (ι' x)) ∧ h' ≤ h ∧ 2 * (h - 1) * (g' - 1) ≤ (g - 1) * (h' - 1)
section C
variable (k F : Type) [Field k] [Field F] [Algebra k F]
def P0 : AddSubgroup (Pic k F) := (DegreeZeroDivisors k F).map (QuotientAddGroup.mk' (Prin k F))
variable {k F}
end C
section H
variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
abbrev FormalPointSum (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] := (F →ₐ[k] E) →₀ ℤ
def cl (x : FormalPointSum k F E) : P0 k E →+ Pic k F := (x.sum fun a c => c • ph a).comp (P0 k E).subtype
def dg (a : F →ₐ[k] E) : ℤ := @Module.finrank F E _ _ a.toRingHom.toAlgebra.toModule
def Adj (u u' : Pic k F →+ Pic k F) : Prop := ∃ (r : ℕ) (G : Fin r → Type) (_ : ∀ i, Field (G i)) (_ : ∀ i, Algebra k (G i)) (a b : ∀ i, F →ₐ[k] G i) (c : Fin r → ℤ),
  (∀ i, IsFunField k (G i)) ∧ ∀ x ∈ P0 k F, u x = ∑ i, c i • ph (b i) (pu (a i) x) ∧ u' x = ∑ i, c i • ph (a i) (pu (b i) x)
def ct (a b : F →ₐ[k] E) (W : HPlace k E) : ℕ := sSup {n | ∀ t, IsUnif W t → ∀ f, a f ∈ W.1 → W.1.valuation (a f - b f) ≤ W.1.valuation t ^ n ∨ n = 0}
def be (g : ℕ) (x y : FormalPointSum k F E) : ℤ := x.sum fun a c => y.sum fun b d => c * d * if a = b then 2 * g * dg a else dg a + dg b - ∑ᶠ W, (ct a b W : ℤ)
end H
def ForallFunctionFieldPairs (H : (k F E : Type) → [Field k] → [Field F] → [Field E] → [Algebra k F] → [Algebra k E] → ℕ → Prop) : Prop :=
  ∀ (k F E : Type) [Field k] [IsAlgClosed k] [Field F] [Field E] [Algebra k F] [Algebra k E] (g : ℕ), IsFunField k F → IsFunField k E → IsGenus k F g → H k F E g
def H1 := ForallFunctionFieldPairs fun k F E _ _ _ _ _ g => (∀ a b : F →ₐ[k] E, a ≠ b → (Function.support (ct a b)).Finite ∧ ct a b = ct b a) ∧
  ∀ (E' : Type) [Field E'] [Algebra k E'] (j : E →ₐ[k] E') (x y : FormalPointSum k F E), IsFunField k E' → be g (x.mapDomain j.comp) (y.mapDomain j.comp) = dg j * be g x y
def H2 := ForallFunctionFieldPairs fun k F E _ _ _ _ _ g => ∀ x : FormalPointSum k F E, 0 ≤ be g x x ∧ (be g x x = 0 ↔ cl x = 0)
def H3 := ForallFunctionFieldPairs fun k F E _ _ _ _ _ g => ∀ u u', Adj u u' → ∀ x : FormalPointSum k F E, (∃ (E' : Type) (_ : Field E') (_ : Algebra k E') (j : E →ₐ[k] E') (x₁ : FormalPointSum k F E'),
    IsFunField k E' ∧ cl x₁ = u.comp (cl (x.mapDomain j.comp))) ∧ ∀ x₁ y y₁ : FormalPointSum k F E, cl x₁ = u.comp (cl x) → cl y₁ = u'.comp (cl y) → be g x₁ y = be g x y₁
end PadicSections.G.FrobeniusCount
namespace PadicSections.G.FrobeniusCount
open PadicSections.B PadicSections.G.Mv Filter
namespace T3
variable {k : Type} [Field k] (A : T3 k) {Sg : Set ℕ} (u : A.PicardMapModTorsion Sg) (q : ℕ) (s : A.G) (𝒰 : Ultrafilter ℕ)
def Rep (N : Subgroup A.G) (e : ℕ) {V : Type} [AddCommGroup V] {n n' : ℕ} (C : C1 V n n') : Prop :=
  ∃ (σ : ConstantPreservingAut₃ k (A.X N)) (σ' : ConstantPreservingAut₃ k (A.Y N)) (i : HPlace k (A.X N) ≃ C.X) (i' : HPlace k (A.Y N) ≃ C.O.Y) (π : Pic k (A.Y N) →+ C.O.B) (y₀ : _),
    IsGeometricLevel₂ A.d A.ρ' N ∧ 0 < e ∧ IsRestrictedAction A.ρ (s ^ e) _ σ ∧ IsRestrictedAction A.ρ' (s ^ e) _ σ' ∧ (∀ x, C.F (i x) = i (HPlace.push σ x)) ∧
    (∀ y, C.O.F (i' y) = i' (HPlace.push σ' y)) ∧ HPlace.push σ' y₀ = y₀ ∧ Function.Surjective π ∧ π.ker = AddSubgroup.zmultiples (pc y₀) ∧
    (∀ y, π (Pic.push σ' y) = C.O.S (π y)) ∧ (∀ y, C.O.a (i' y) = π (pc y)) ∧ C.e * C.e = C.e ∧ (∀ z, C.e z = 0 ↔ z ∈ TorsionPrimeTo C.O.B Sg) ∧
    (∀ x (y : Pic k (A.Y N)), u N (pc x) = y → C.b (i x) = C.e (π y)) ∧
    ∀ h h' : ℕ, IsGenus k (A.X N) h → IsGenus k (A.Y N) h' → n' = 2 * h - 2 ∧ n = 2 * h' - 2 ∧
      ∀ K : HDiv k (A.Y N), K.deg = 2 * h' - 2 → Module.finrank k (LSp K) = h' → C.κ = π (QuotientAddGroup.mk K)
end T3
end PadicSections.G.FrobeniusCount
