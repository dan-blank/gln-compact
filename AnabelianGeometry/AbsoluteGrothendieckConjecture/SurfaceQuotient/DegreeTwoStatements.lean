import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Statement

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

inductive IndexPCharacterChain {G : Type} [Group G] (Z A : Subgroup G) : Subgroup G → Prop
  | refl : Z ≤ A → IndexPCharacterChain Z A A
  | step (B B' : Subgroup G) (lam : B →* Multiplicative (ZMod (p ^ 2))) : IndexPCharacterChain Z A B → Function.Surjective lam →
      (∀ y : B, (y : G) ∈ Z → lam y = 1) → B' ≤ B →
      (∀ y : B, (y : G) ∈ B' ↔ (p : ZMod (p ^ 2)) ∣ (lam y).toAdd) → IndexPCharacterChain Z A B'

section
variable {G : Type} [Group G] [TopologicalSpace G]
def BB (N : Subgroup G) (c : ℕ) : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A] [DistribMulAction G A], (∃ k : ℕ, ∀ a : A, p ^ k • a = 0) →
    IsOpen {y : G | ∀ a : A, y • a = a} → (∀ n ∈ N, ∀ a : A, n • a = a) →
    ∀ β : G → A, IsLocallyConstant (fun n : N => β n) → (∀ n ∈ N, ∀ n' ∈ N, β (n * n') = β n + β n') →
      (∀ y : G, ∀ n ∈ N, β (y * n * y⁻¹) = y • β n) →
      ∃ φ : G → A, IsLocallyConstant φ ∧ (∀ y z : G, φ (y * z) = φ y + y • φ z) ∧ ∀ n ∈ N, φ n = p ^ c • β n
variable {M : Type} [AddCommGroup M] [TopologicalSpace M]
def IsContinuousHomOn (U : Subgroup G) (χ : G → M) : Prop := ContinuousOn χ U ∧ ∀ y ∈ U, ∀ z ∈ U, χ (y * z) = χ y + χ z
def Inv (R U : Subgroup G) (β : G → M) : Prop := IsContinuousHomOn R β ∧ ∀ u ∈ U, ∀ r ∈ R, β (u * r * u⁻¹) = β r
def Ext (R U : Subgroup G) (β : G → M) : Prop := ∃ χ : G → M, IsContinuousHomOn U χ ∧ ∀ r ∈ R, χ r = β r
def cor (U U' : Subgroup G) (β : G → M) (r : G) : M :=
  ∑ᶠ q : U ⧸ U'.subgroupOf U, β ((q.out : G)⁻¹ * r * (q.out : G))
def Fam (R : Subgroup G) (U : ℕ → Subgroup G) (β : ℕ → G → M) : Prop :=
  (∀ i : ℕ, Inv R (U i) (β i)) ∧ ∀ i : ℕ, ∀ r ∈ R, β i r = cor (U i) (U (i + 1)) (β (i + 1)) r
def Fix (R : Subgroup G) (U : ℕ → Subgroup G) (β : ℕ → G → M) : Prop :=
  ∀ (i : ℕ) (y : G), Ext R (U i) fun r : G => β i (y * r * y⁻¹) - β i r
end

def One {Φ : Type} [Group Φ] [TopologicalSpace Φ] (R B : Subgroup Φ) (β₀ : Φ → ZMod p) : Prop :=
  ∃ (Φ' : Type) (_ : Group Φ') (_ : TopologicalSpace Φ') (_ : IsTopologicalGroup Φ') (_ : CompactSpace Φ')
    (_ : T2Space Φ') (_ : TotallyDisconnectedSpace Φ') (d : ℕ) (x : Fin d → (⊤ : Subgroup Φ')) (θ : Φ' →* Φ) (r : Φ'),
    ProP p Φ' ∧ FreeSys p ⊤ d x ∧ Continuous θ ∧ (∀ y : Φ', θ y ∈ B) ∧ (∀ y ∈ B, ∃ z : Φ', y * (θ z)⁻¹ ∈ R) ∧
    θ r ∈ R ∧ β₀ (θ r) ≠ 0 ∧ (Subgroup.normalClosure {r}).topologicalClosure = R.comap θ ∧
    ∀ (O : Subgroup Φ') [O.Normal], IsOpen (O : Set Φ') → R.comap θ ≤ O →
      DualityKoszulLatticeNorm.HasPoincareDualityClassAtLevel p (R.comap θ) (fun z : Φ' => β₀ (θ z)) O

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
