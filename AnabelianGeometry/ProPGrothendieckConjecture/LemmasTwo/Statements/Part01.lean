import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Defs

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {g n g' n' : ℕ} {K Ω P E D E' : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] [Group D] [TopologicalSpace D] [Group E'] [TopologicalSpace E']
  (X : Mx (cy p K Ω) g n P E) (ι : Ω →+* PadicAlgCl p) {k : IntermediateField K Ω} (X' : Mx (cy p k Ω) g' n' D E') {O : Subgroup P} (r : O →* D)
abbrev LocalExtensionCondition : Prop := LayerCohomologyPowerIsMotivic p (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom
def ClassPreservedAt [Pf P] (y : P) : Prop := ∀ᶠ z in 𝓝 1, z ∈ PairsOverPlace X.π.toMonoidHom ι → ∃ q, z.1 * X.j y * z.1⁻¹ ∈ (Cyc (q * y * q⁻¹)).map X.j.toMonoidHom
def IsLocalCurveAction (𝓙 : Set (Set D)) (i : D → P) : Prop := ∃ (N : Subgroup (E × padicAbsGaloisGroup p)) (κ : N →* MulAut D), IsClosed (N : Set (E × padicAbsGaloisGroup p)) ∧ ↑N ⊆ PairsOverPlace X.π.toMonoidHom ι ∧ IsOpen (Prod.snd '' (N : Set (E × padicAbsGaloisGroup p))) ∧
  (∀ z, z ∈ N ∧ z.2 = 1 ↔ ∃ d, z = (X.j (i d), 1)) ∧ (∀ z d, X.j (i (κ z d)) = z.1.1 * X.j (i d) * z.1.1⁻¹) ∧ MarkedSurfaceGroups.ActsAsOnCurve p κ (·.1.2) Set.univ {p} 𝓙
end
def ShrinkingClaim : Prop := ∀ (E : Type) [Group E] [TopologicalSpace E] [Pf E] (N A : Subgroup E) (V : Set E), IsClosed (N : Set E) → IsClosed (A : Set E) → A.Normal → V ∈ 𝓝 1 → (A : Set E) * N ∈ 𝓝 1 → ((A : Set E) ∩ V) * ((N : Set E) ∩ V) ∈ 𝓝 (1 : E)
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P]
structure LeafData₃ (S : CuspidalExtension.ProPSurfaceGroup p 0 r P) (l : ℕ) (D : Type) [Group D] [TopologicalSpace D] where
  T : CuspidalExtension.ProPSurfaceGroup p 0 (l + 1) D
  i : D →ₜ* P
  inj : Injective i
  z : Fin (l + 1)
  a : Fin l → AbsoluteGenusZero.Cusp₂ S
  u : ℤ_[p]ˣ
variable {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {l : ℕ} {D : Type} [Group D] [TopologicalSpace D] (Y : LeafData₃ S l D) (O : Subgroup P)
variable {O}
end
end ProPGrothendieck.MotivicMarkedExtensions
