import Functoriality.SmallRank.Statements.MaassForms.RealPlace
import Functoriality.SmallRank.Statements.SymplecticTransfer.ReducedHypotheses02

open scoped NumberField Pointwise Matrix Kronecker
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
section
variable {m n : ℕ} {A : Type} [CommRing A]

noncomputable def dg (χ : Fin n → G → Aˣ) : Rep n A := fun g =>
  ⟨Matrix.diagonal fun j => (χ j g : A), Matrix.diagonal fun j => ((χ j g)⁻¹ : Aˣ),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩
noncomputable def kroneckerGL₂ (g w : GL (Fin m) A) : GL (Fin (m * m)) A :=
  Units.map (Matrix.reindexAlgEquiv A A finProdFinEquiv).toMulEquiv.toMonoidHom
    (Matrix.GeneralLinearGroup.kronecker g w)
noncomputable def tens (r w : Rep m A) : Rep (m * m) A := fun g => kroneckerGL₂ (r g) (w g)
noncomputable def tw (r : Rep m A) (θ : G → Aˣ) : Rep m A := fun g => dg (fun _ => θ) g * r g
open Classical in
def IsInd (L M : Fld) (σ : Fin m → G) (θ : G → Aˣ) (w : Rep m A) : Prop :=
  ∀ g ∈ Gal L, ∀ i j, (w g).val i j =
    if (σ i)⁻¹ * g * σ j ∈ Gal M then (θ ((σ i)⁻¹ * g * σ j) : A) else 0
end

structure Cyc (m : ℕ) (F F' E₀ : Fld) (σ : Fin m → G) : Prop where
  sol : SolStep F F'
  tr : TR F'
  mem : ∀ j, σ j ∈ Gal (F ⊔ E₀)
  hom : ∃ ξ : G → Multiplicative (ZMod m), IsHom (Gal F) ξ ∧ (∀ g ∈ Gal F, ξ g = 1 ↔ g ∈ Gal F') ∧
    ∀ j, ξ (σ j) = Multiplicative.ofAdd (j.val : ZMod m)

def Big {m l : ℕ} [Fact l.Prime] (S : Set (GL (Fin m) (kl l))) : Prop :=
  ∃ (f : ℕ) (F' : GL (Fin m) (kl l) →* GL (Fin m) (kl l)) (N₀ H H₁ : Subgroup (GL (Fin m) (kl l)))
    (X : GL (Fin m) (kl l)), 23 ≤ l ^ f ∧
    ((∀ g, (F' g).val = g.val.map (· ^ l ^ f)) ∨ ∀ g, (F' g).val = (g⁻¹.val.map (· ^ l ^ f))ᵀ) ∧
    N₀ = F'.eqLocus (MonoidHom.id _) ⊓ Matrix.GeneralLinearGroup.det.ker ∧
    (H : Set (GL (Fin m) (kl l))) = S ∧ H₁ = H.map (MulAut.conj X).toMonoidHom ∧ Finite H ∧
    N₀ ≤ H₁ ∧ H₁ ≤ F'.eqLocus (MonoidHom.id _) ⊔ Subgroup.center _ ∧ ¬ l ∣ N₀.relIndex H₁ ∧
    ⁅N₀, N₀⁆ = N₀

variable {m : ℕ} (W : World m)

def IsPotentiallyCrystalline (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep m (Ol l)) : Prop :=
  ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ W.cris l k' P ρ
def IsCrystallineDiagonalizable (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep m (Ol l)) : Prop :=
  ∃ χ : Fin m → G → (Ol l)ˣ, IsRep (loc k P) (dg χ) ∧ W.cris l k P (dg χ) ∧ W.simB l k P ρ (dg χ)
structure Ch (F' E₀ : Fld) {l : ℕ} [Fact l.Prime] (θ : G → (Ol l)ˣ) : Prop where
  rep : IsRep (Gal (F' ⊔ E₀)) (dg (n := m) fun _ => θ)
  pol : ∀ s ∈ Gal F', s ∉ Gal E₀ → ∀ g ∈ Gal (F' ⊔ E₀),
    eps l g ^ (m * m - m) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1
  alg : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsPotentiallyCrystalline W l (F' ⊔ E₀) P (dg fun _ => θ)

def CycEx : Prop :=
  ∀ (m : ℕ) (F E₀ N₀ : Fld) (B : Finset ℕ), m.Prime → m ≠ 2 → TR F → ImaginaryQuadratic E₀ →
    FiniteDimensional ℚ N₀ → F ≤ N₀ → ∃ F' σ, Cyc m F F' E₀ σ ∧ (∀ j, σ j ∈ Gal N₀) ∧
      ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → SplitAt P F F'

def Teich : Prop := ∀ (l : ℕ) [Fact l.Prime], ∃ ω : (kl l)ˣ →* (Ol l)ˣ,
  ∀ x, IsLocalRing.residue (Ol l) (ω x) = x

def IndEx : Prop :=
  ∀ (m : ℕ) (W : World m) (l : ℕ) [Fact l.Prime] (F F' E₀ : Fld) σ (θ : G → (Ol l)ˣ), Odd m → TR F →
    ImaginaryQuadratic E₀ → Cyc m F F' E₀ σ → Ch W F' E₀ θ → ∃ w, IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ w ∧
      IsRep (Gal (F ⊔ E₀)) w ∧ ∀ r : Rep m (Ol l), Polar F E₀ r → Polar F E₀ (tens r w)

end TensorProductLifting
