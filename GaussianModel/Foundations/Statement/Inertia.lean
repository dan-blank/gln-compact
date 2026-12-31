import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Operators
import GaussianModel.Foundations.Galois.Cocycle.Main
import GaussianModel.Foundations.CompactLieGroups.Defs

noncomputable section
namespace GaussianFoundations.Inertia
open GaussianFoundations.Galois GaussianFoundations.Lie PowerSeries Filter Topology
open Laurent (Op)
open scoped LaurentSeries

def substitute {R : Type} [Ring R] (x τ : R⟦X⟧) : R⟦X⟧ := .mk fun n => ∑ i ∈ Finset.range (n + 1), coeff i x * coeff n (τ ^ i)

section
variable (F L : Lin) [Sited F] [Sited L]

class Rich : Prop where
  out : (⊤ : SubField F).Rich

variable {F} in
def OnConstant (x : (Op F)⸨X⸩) : Prop := ∀ (g : Equiv.Perm Site) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) → ∀ ε > 0,
  ∃ (θ e : Op F) (a b : (Op F)⸨X⸩), IsUnit θ ∧ On Rᶜ θ.graph ∧ ‖e‖ < ε ∧
    ∀ i, θ * x.coeff i - g • x.coeff i * θ = (a * HahnSeries.C e * b).coeff i

def laurent : Subring (Op F)⸨X⸩ := .closure {x | OnConstant x}

structure LaurentField where
  op : laurent F →+* Op L
  rank (x : laurent F) (a : Op F) : x.1 = HahnSeries.C a → ‖op x‖ = ‖a‖
  copy (g : Equiv.Perm Site) (x y : laurent F) : (∀ i, y.1.coeff i = g • x.1.coeff i) → op y = g • op x

variable {F L} (T : LaurentField F L) {k : Type} [Field k]

def LaurentField.field : SubField L := ⨆ x, .single (T.op x).graph

def LaurentField.Gives (x : (Op F)⸨X⸩) (y : Op L) : Prop := ∃ h, T.op ⟨x, h⟩ = y

def IsScalars (ω : k →+* Op F) : Prop := ∀ x, x ∈ ω.range ↔ ∀ g : Equiv.Perm Site, g • x = x

def LaurentField.ComesFrom (ω : k →+* Op F) (N : SubField L) : Prop :=
  ∃ (S : LaurentField F L) (τ : k⟦X⟧) (φ : k⸨X⸩ →+* k⸨X⸩), S.field = N ∧ constantCoeff τ = 0 ∧
    (∀ (x : (Op F)⟦X⟧) y, T.Gives x y → S.Gives (substitute x (τ.map ω)) y) ∧
    (∀ x : k⟦X⟧, φ x = substitute x τ) ∧ φ.Finite ∧ @IsGalois _ _ _ _ φ.toAlgebra

def LaurentField.IsRoot (p : ℕ) (N : SubField L) : Prop :=
  ∃ (n : ℕ) (s : Op L), ¬p ∣ n ∧ (∀ g : Equiv.Perm Site, g • s = s) ∧ T.Gives (X : (Op F)⟦X⟧) (s ^ n) ∧ N = T.field ⊔ .single s.graph

def LaurentField.HasFrobenius {G : Type} [Group G] [TopologicalSpace G] (ρ : Action G L) (q : ℕ) : Prop :=
  ∃ φ : SitedFieldEmbedding L L, (∀ (x : (Op F)⟦X⟧) y z, T.Gives x y → T.Gives (substitute x (X ^ q)) z → y.map φ.toHom = z) ∧
    ∀ g, φ.comp (ρ g) = (ρ g).comp φ

end

def TheoremB : Prop :=
  ∀ (F L : Lin) [Tensor F] [Complete F] [Rich F] [Tensor L] [Complete L] (Ω : Type) [Field Ω] (ω : Ω →+* Op F) (T : LaurentField F L)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] (ρ : Action G L) (p q : ℕ) [CharP Ω p],
    IsClosure (⊤ : SubField F) ⊤ → IsScalars ω → ρ.Faithful → ρ.fixed = T.field → 2 ≤ q → T.HasFrobenius ρ q →
      let G₀ := Subgroup.connectedComponentOfOne G
      (p = 0 ∨ q.Coprime p → IsQuaternionic G₀ ∧ T.IsRoot p (ρ.fixedBy G₀)) ∧
      ∀ [Fact p.Prime], (∃ n, q = p ^ n) → IsQuaternionic G₀ ∧ ∃ i : AlgebraicClosure (ZMod p) →+* Ω, T.ComesFrom (ω.comp i) (ρ.fixedBy G₀)

end GaussianFoundations.Inertia
