import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup
import AnabelianGeometry.ProPGrothendieckConjecture.GenusZeroStatement
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData isFrameBelow)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
def Kx {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (x : Q) : Subgroup Q := (Subgroup.normalClosure {x}).topologicalClosure
def HasWeightsZeroOneAlong (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (κ : E → Q → Q) (r : E → padicAbsGaloisGroup p) (S : Set E) : Prop :=
  ∀ (O : OpenSubgroup Q) (f : O →* Multiplicative ℂ_[p]), Continuous f → (fun u => (f u).toAdd) ∈ Submodule.span ℂ_[p] {ψ : O → ℂ_[p] | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧ ∃ m : ℕ, m ≤ 1 ∧
    ∀ᶠ e in nhds (1 : E), e ∈ S → ∀ u v : O, (v : Q) = κ e u → ψ v = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) ^ m * r e • ψ u}
def A4 (T : ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] (g n : ℕ), (_ _ : Fin g → Q) → (Fin n → Q) → (Q →* E) → (E →* padicAbsGaloisGroup p) → (E →* MulAut Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (g n : ℕ) (α β : Fin g → Q) (x : Fin n → Q) (j : Q →* E) (r : E →* padicAbsGaloisGroup p) (κ : E →* MulAut Q), p ≠ 2 → ProP p Q → CuspedSurfaceGroupWeights.MarkSys p α β x → Continuous j → Function.Injective j → Continuous r →
    IsOpen (r.range : Set (padicAbsGaloisGroup p)) → (∀ e q, j (κ e q) = e * j q * e⁻¹ ∧ r (j q) = 1) → (∀ e, r e = 1 → ∃ q, κ e = MulAut.conj q) →
    (∀ c, ∃ u : Multiplicative ℤ_[p] →* Q, Continuous u ∧ u (.ofAdd 1) = x c ∧ ∀ e, ∃ q, κ e (x c) = q * u (.ofAdd (padicCyclotomicChar (r e) : ℤ_[p]ˣ)) * q⁻¹) → HasWeightsZeroOneAlong p (fun e => κ e) r Set.univ → T p Q E g n α β x j r κ
def FibreTransport₂ : Prop := ∀ (p : ℕ) (P : Set ℕ) (Q Q' k κ k' κ' : Type) [Group Q] [TopologicalSpace Q] [Group Q'] [TopologicalSpace Q'] [Field k] [Field κ] [Algebra k κ] [Field k'] [Field κ'] [Algebra k' κ']
  (φ : Q ≃* Q') (f : k ≃+* k') (ι : κ ≃+* κ') 𝓘 (R : (κ ≃ₐ[k] κ) → (Q → Q) → Prop) (R' : (κ' ≃ₐ[k'] κ') → (Q' → Q') → Prop), Continuous φ → (∀ a, ι (algebraMap k κ a) = algebraMap k' κ' (f a)) →
  (∀ σ σ' c, (∀ y, ι (σ y) = σ' (ι y)) → R' σ' c → R σ (φ.symm ∘ c ∘ φ)) → SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p P 𝓘 R → SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p P ((φ '' ·) '' 𝓘) R'
end ProPGrothendieck.SurfaceGroupOuterActions.K
