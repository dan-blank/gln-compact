import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.UnramifiedExtension

namespace ProPGrothendieck.SO.W
open MulAut
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
abbrev Fr := ∀ (Q E : Type) [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E], (Q →* E) → (E →* MulAut Q) → Subgroup E → Prop
variable (𝒜 : Fr)
def ForallFramesInClass (T : ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E], (Q →* E) → (E →* MulAut Q) → Subgroup E → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] j κ Γ, p ≠ 2 → 𝒜 Q E j κ Γ → T p Q E j κ Γ
def K0 : Prop := ForallFramesInClass 𝒜 fun _ _ _ E _ _ _ _ _ j κ Γ => Continuous j ∧ Function.Injective j ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧ Γ.Normal ∧ IsClosed (Γ : Set E) ∧
  ∃ (X : Type) (_ : Group X) (_ : TopologicalSpace X) (_ : IsTopologicalGroup X) (_ : T2Space X) (_ : TotallyDisconnectedSpace X) (π : E →* X), Continuous π ∧ π.ker ⊓ Γ = j.range
def AE' (Q : Type) [Group Q] [TopologicalSpace Q] (T : ∀ (E : Type) [Group E] [TopologicalSpace E], (Q →* E) → (E →* MulAut Q) → Subgroup E → Prop) : Prop :=
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] j κ Γ, 𝒜 Q E j κ Γ → T E j κ Γ
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights MarkedSurfaceGroups in
def VF' : Prop := SurfaceGraphMultiplier.ForallMarkedGraphs fun p _ F _ _ _ _ _ G => AE' 𝒜 F fun E _ _ j κ Γ => ∀ u : E →* ℤ_[p]ˣ, Continuous u → (∀ᶠ e in nhds 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (κ e) (u e) G) → (∀ e, κ e ∈ (conj : F →* _).range → u e = 1) → ∀ v, ∃ (M : MarkedGroupWithDouble p) (ι : M.Q →* F) (N : Subgroup E) (j' : M.Q →* N) (κ' : N →* MulAut M.Q),
  Continuous ι ∧ Function.Injective ι ∧ ι.range = G.D v ∧ M.g = G.gv v ∧ M.n + 1 = G.nv v ∧ IsClosed (N : Set E) ∧ 𝒜 _ _ j' κ' (Γ.subgroupOf N) ∧ (∀ e y, κ e.1 (ι y) = ι (κ' e y)) ∧ (∀ e, ∃ τ, M.RaisesMarksToPower (κ' e) (u e) τ) ∧
    (∀ᶠ e in nhds 1, ∃ q, j q * e ∈ N) ∧ ∀ y ≠ 1, ∀ e f, f * ι y * f⁻¹ ∈ Cyc (G.c e) → y ∈ Cusp M.x
def TV' : Prop := SurfaceGraphMultiplier.ForallMarkedGraphs fun p _ F _ _ _ _ _ G => AE' 𝒜 F fun _ _ _ _ κ Γ => (∀ᶠ e in nhds 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (κ e) (1 : ℤ_[p]ˣ) G ∧ (e ∈ Γ → ∀ v, ∃ f, ∀ d ∈ G.D v, κ e d = f * d * f⁻¹)) → ¬ HasInfiniteOuterImage κ Γ
end ProPGrothendieck.SO.W
