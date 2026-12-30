import ZilberPink.UniversalFamily.Statement
import ZilberPink.Siegel.CommutativeAlgebraStatements

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1
open Matrix Complex SiegelZilberPink Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev Sub (r : ℕ) := Submodule ℚ (Matrix (Fin r) (Fin r) ℚ)
def tau (T : Pt (g + r)) : Pt g := T.submatrix (Fin.castAdd r) (Fin.castAdd r)
def pur {R : Type} (A : Mat (g + r) R) : Mat g R :=
  A.submatrix (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r))
def frm (T : Pt (g + r)) : Mat (g + r) ℂ := fromCols (omR T) (Matrix.of fun a =>
  Fin.addCases (fun i => star (omR T a (Fin.castAdd r i))) fun j => low ℂ g j a)
def gr (T : Pt (g + r)) : Mat (g + r) ℂ := frm T * fromBlocks (I • 1) 0 0 (-I • 1) * (frm T)⁻¹
def toC {G : ℕ} (A : Mat G ℚ) : Mat G ℂ := A.map (Rat.cast : ℚ → ℂ)
def cs {G : ℕ} (𝔩 : Lie G) : Submodule ℂ (Mat G ℂ) := Submodule.span ℂ (toC '' (𝔩 : Set (Mat G ℚ)))
def IsPar (A : Mat (g + r) ℚ) : Prop := IsSymplecticLie A ∧ ∃ c : ℚ, ∀ j, A *ᵥ low ℚ g j = c • low ℚ g j
def Nor (𝔩 : Lie (g + r)) (T : Pt (g + r)) : Prop :=
  T ∈ mixed g r ∧ (∀ A ∈ 𝔩, IsPar A) ∧ ∀ A ∈ 𝔩, gr T * toC A - toC A * gr T ∈ cs 𝔩
def Adm (𝔥 : Lie (g + r)) (T : Pt (g + r)) : Prop := T ∈ mixed g r ∧ (∀ A ∈ 𝔥, IsPar A) ∧ gr T ∈ cs 𝔥
def ws (𝔩 : Lie (g + r)) (T₀ : Pt (g + r)) : Set (Pt (g + r)) := {T ∈ mixed g r | gr T - gr T₀ ∈ cs 𝔩}
def md {G : ℕ} (𝔩 : Lie G) (T : Pt G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => omL T * toC A * omR T) '' (𝔩 : Set (Mat G ℚ))))
def mt (T : Pt (g + r)) : Lie (g + r) := sInf {𝔥 | gr T ∈ cs 𝔥}
def un (g : ℕ) (𝔲 : Sub r) : Lie (g + r) := LieSubalgebra.lieSpan ℚ _
  {A | ∃ S ∈ 𝔲, A = fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0}
def mtu (𝔲 : Sub r) (T : Pt (g + r)) : Lie (g + r) := mt T ⊔ un g 𝔲
def Sz (𝔥 : Lie (g + r)) (N : ℕ) : Prop := ∃ γ : Sp (g + r), InP γ ∧ 𝔥.toSubmodule ≤ Submodule.span ℚ
  {A ∈ 𝔥 | ∃ B : Mat (g + r) ℤ, (∀ i j, |B i j| ≤ N) ∧ toQ B = toQ γ.1 * A * toQ γ⁻¹.1}

def sys (T : Pt (g + r)) (y : SymplecticIndex (g + r) → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin (g + r) → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin (g + r) → ℂ := fun j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + a j
    let b : Fin (g + r) → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
abbrev Kx (g r M : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2} × LevelCharacteristic g M
def co (M : ℕ) (T : Pt (g + r)) (k : Kx g r M) : ℂ := sys T (Sum.elim
  (Fin.addCases (fun i => ((k.2 (.inl i) : ℕ) : ℚ) / M) fun _ => 0)
  (Fin.addCases (fun i => ((k.2 (.inr i) : ℕ) : ℚ) / M) fun j =>
    k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -1 else 0))
def stb (g r M : ℕ) : Subgroup (Sp (g + r)) :=
  Subgroup.closure {γ | InP γ ∧ ∀ T ∈ mixed g r, Par (co M T) (co M (act γ.1 T))}
def mon {κ κ' : Type} (α : κ' → κ →₀ ℕ) (x : κ → ℂ) (i : κ') : ℂ := (α i).prod fun k e => x k ^ e
def vec (o : Option {p : Fin r × Fin r // p.1 ≤ p.2}) (j : Fin r) : ℚ :=
  o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def Like {M : ℕ} (𝔲 : Sub r) (β β' : Kx g r M →₀ ℕ) : Prop := β.degree = β'.degree ∧ ∀ S ∈ 𝔲,
  (β.sum fun k e => (e : ℚ) * (vec k.1 ⬝ᵥ S *ᵥ vec k.1)) = β'.sum fun k e => (e : ℚ) * (vec k.1 ⬝ᵥ S *ᵥ vec k.1)
structure Mod (g r M : ℕ) (𝔲 : Sub r) where
  n : ℕ
  α : Fin n → Kx g r M →₀ ℕ
  𝒯 : Finset (Finset (Fin n))
  symm : ∀ S ∈ 𝔲, S.IsSymm
  model : F.Model (mixed g r) (fun T => mon α (co M T)) 𝒯
  sep : ∀ T ∈ mixed g r, ∀ T' ∈ mixed g r,
    Par (mon α (co M T)) (mon α (co M T')) ↔ T' ∈ orb (stb g r M) (ws (un g 𝔲) T)
  perm : ∀ π : LevelCharacteristic g M ≃ LevelCharacteristic g M, ∀ i, ∃ i', α i' = (α i).mapDomain (Prod.map id π)
  hom : ∀ i i', Like 𝔲 (α i) (α i')
  gen : ∀ T ∈ mixed g r, ∀ s : Finset (Kx g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, Like 𝔲 β β') →
    ∃ (γ : Kx g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
      ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l)
namespace Mod
variable {M : ℕ} {𝔲 : Sub r} (D : Mod g r M 𝔲)
def θ (T : Pt (g + r)) : Fin D.n → ℂ := mon D.α (co M T)
abbrev fm := F.fm D.θ
def Spc (_ : Mod g r M 𝔲) (S : Set (Pt (g + r))) : Prop :=
  ∃ 𝔥 T, Adm 𝔥 T ∧ un g 𝔲 ≤ 𝔥 ∧ S = orb (stb g r M) (ws 𝔥 T)
def sp (_ : Mod g r M 𝔲) (T : Pt (g + r)) : Set (Pt (g + r)) := orb (stb g r M) (ws (mtu 𝔲 T) T)
def Cx (_ : Mod g r M 𝔲) (S : Set (Pt (g + r))) (N : ℕ) : Prop :=
  ∃ 𝔥 T, Adm 𝔥 T ∧ Sz 𝔥 N ∧ S = orb (stb g r M) (ws 𝔥 T)
end Mod
def shuffle (g₁ r₁ g r : ℕ) : Fin (g₁ + r₁) ⊕ Fin (g + r) ≃ Fin ((g₁ + g) + (r₁ + r)) :=
  ((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)).trans
    ((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv)
def bsum {g₁ r₁ : ℕ} (s : Pt (g₁ + r₁)) (T : Pt (g + r)) : Pt ((g₁ + g) + (r₁ + r)) :=
  reindex (shuffle g₁ r₁ g r) (shuffle g₁ r₁ g r) (fromBlocks s 0 0 T)
def MArc (T : ℂ → Pt (g + r)) : Prop := Hol (ent T) ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ mixed g r
end HypothesesPart1
