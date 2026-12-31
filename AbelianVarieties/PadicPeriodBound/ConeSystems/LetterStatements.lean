import AbelianVarieties.PadicPeriodBound.ConeSystems.ConeSystemStatements
import AbelianVarieties.PadicPeriodBound.ConeSystems.Statement
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Parts.Rows

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N

structure Lt (b : Base) where
  N : ℕ → ℕ
  [nz : ∀ j, NeZero (N j)]
  J : ℕ → ℕ
  ν : ∀ j, UniformizingLabelling (Fin (J j) → ZMod (N j)) (N j ^ J j)
  N_top : Tendsto N b.U atTop
  J_top : Tendsto J b.U atTop
  J_le : ∀ᶠ j in (b.U : Filter ℕ), J j ^ 2 * Real.log (N j) ≤ b.H₀ j ∧ J j ≤ Real.log (N j)
attribute [instance] Lt.nz
variable {b : Base}
namespace Lt
variable (Λ : Lt b)
abbrev Ω (j : ℕ) := Fin (Λ.J j) → ZMod (Λ.N j)
def t (j : ℕ) : ℝ := Real.log (Λ.N j)
abbrev Var := ∀ j, Setoid (Λ.Ω j)
abbrev LetterPermutations := ∀ j, Equiv.Perm (Λ.Ω j)
def π (g : Λ.LetterPermutations) (j : ℕ) : GG Name := (Λ.ν j).π (g j)
def fil {F : Type} [Field F] (W : LeveledPartitionPartyModel F) (j : ℕ) (Y : Setoid (Λ.Ω j)) : W.M.F :=
  (NNReal.sqrt (Λ.t j).toNNReal)⁻¹ • W.F ((Λ.ν j).par Y)
abbrev LetterFamily (R : Type) := ∀ j, Λ.Ω j → R → ZMod (Λ.N j)
variable {Λ} {R : Type}
def Uni (Z : Λ.LetterFamily R) : Prop := ∀ᶠ j in (b.U : Filter ℕ), Unif (Z j)
def mv (g : Λ.LetterPermutations) (Z : Λ.LetterFamily R) : Λ.LetterFamily R := fun j ω => Z j ((g j).symm ω)
def lin {R' : Type} [Fintype R] (a : ∀ j, Matrix R' R (ZMod (Λ.N j))) (Z : Λ.LetterFamily R) : Λ.LetterFamily R' := fun j ω => a j *ᵥ Z j ω
def cell₃ (μ : ℕ → ℕ) (Z : Λ.LetterFamily R) : Λ.Var := fun j => Setoid.ker fun ω => cell (fun _ => μ j) (Z j ω)
def low (μ : ℕ → ℕ) (Z : Λ.LetterFamily R) : Λ.Var := fun j => Setoid.ker fun ω r => res (μ j) (Z j ω r)
end Lt
section
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b k) {Λ : Lt b}
def Sys.pt (ι : ExponentialSizeIndexSets b) (Y : Λ.Var) : S.X ι := S.par fun j _ => Λ.fil (W j) j (Y j)
structure Sys.PointsFollowRenamings {ι : ExponentialSizeIndexSets b} {R : Type} (K : Set (S.X ι)) (y : Λ.LetterFamily R → S.X ι) : Prop where
  mem : ∀ Z, Lt.Uni Z → y Z ∈ K
  ren : ∀ g Z, Lt.Uni Z → S.ren (Λ.π g) (y Z) = y (Lt.mv g Z)
  congr : ∀ Z Z', (∀ᶠ j in (b.U : Filter ℕ), Z j = Z' j) → y Z = y Z'
end
structure Cx (A : Arith) {n l d : ℕ} {Δ : Seeded n} (D : Datum Δ l d) : Type 2 where
  prime : l.Prime
  pos : 0 < d
  spread : D.Spread
  b : Base
  a : ℕ → ℕ
  [nz : ∀ j, NeZero (l ^ a j)]
  τ : ℕ → ℕ
  ν : ∀ j, UniformizingLabelling (Fin (τ j) → ZMod (l ^ a j)) ((l ^ a j) ^ τ j)
  N_top : Tendsto (fun j => l ^ a j) b.U atTop
  τ_top : Tendsto τ b.U atTop
  J_le : ∀ᶠ j in (b.U : Filter ℕ), τ j ^ 2 * Real.log (l ^ a j : ℕ) ≤ b.H₀ j ∧ τ j ≤ Real.log (l ^ a j : ℕ)
  τ_le : ∀ j, τ j ^ 12 ≤ a j ∧ a j < (τ j + 1) ^ 12 ∧ 1 ≤ τ j
  H₀_eq : ∀ j, b.H₀ j = (a j + 2) ^ (D.C + 2)
  X : ℕ → ℕ
  X_eq : ∃ q : ℕ, ∀ᶠ j in (b.U : Filter ℕ), X j ^ (D.C + 6) ≤ l ^ a j ∧ l ^ a j ≤ q * X j ^ (D.C + 6)
  m : ℕ → ℕ
  m_eq : ∀ᶠ j in (b.U : Filter ℕ), m j = X j / a j
  c₀ : ℝ
  c₀_pos : 0 < c₀
  kit : LevelFreeData Δ
  σ : ∀ j, Short Δ D.M D.e (l ^ a j) ((a j + 2) ^ D.C) (a j) (D.r (a j))
  ops : ∀ j, Ops kit (σ j)
  F : Fld
  ι : ∀ j, F.L j →+* ℂ
  gi : ∀ j, GaussianInt →+* 𝓞 (F.L j)
  gi_eq : ∀ j x, ι j (gi j x) = GaussianInt.toComplex x
  Hm : ∀ j, Matrix (σ j).G (σ j).G (𝓞 (F.L j))
  H_lift_eq : ∀ j g k, ι j (Hm j g k) = (σ j).H g k
  Height_le_const_mul : ∃ C : ℝ, ∀ j, HasEntriesOfHouseLe (C * b.H₀ j) (Hm j)
  φ : ∀ j, Plc (F.L j) → (ℂ ≃+* ℂ)
  φ_eq : ∀ j (v : Plc (F.L j)) g k, v.ρ (Hm j g k) ^ v.p.1 = v.ρ (Hm j (g * (⟨D.r _ (φ j v), (σ j).r_mem _⟩ : (σ j).G)⁻¹) k)
  S : Sight b F
  et_eq : ∀ j, S.et j = τ j * m j ∧ S.r j = τ j ^ 2 * m j ∧ b.H₀ j ^ 4 ≤ m j ∧ Real.log (S.r j) ≤ b.H₀ j ^ 2
  γ : ∀ j, S.P j → (ℂ ≃+* ℂ)
  γ_eq : ∀ j p, γ j p Complex.I = Complex.I ∧ ∀ x, S.σ j p x = γ j p (ι j x)
  W : GlobalLocalConeSystem A b F
  W₀ : GlobalLocalConeSystem A b Rat
  lk : ∀ S', Look W W₀ S'
  heavy : IsHeavyPlaceFamily b (F := F) S.et (fun j => {v | c₀ * X j ≤ v.p.1 ∧ v.p.1 ≤ X j}) ∧
    IsHeavyPlaceFamily b (F := Rat) S.et fun j => {v | c₀ * X j ≤ v.p.1 ∧ v.p.1 ≤ X j}
attribute [instance] Cx.nz

namespace Cx
variable {A : Arith} {n l d : ℕ} {Δ : Seeded n} {D : Datum Δ l d} (c : Cx A D)
abbrev Λ : Lt c.b := { N := fun j => l ^ c.a j, J := c.τ, ν := c.ν, N_top := c.N_top, J_top := c.τ_top, J_le := c.J_le }
abbrev Zn (j : ℕ) := ZMod (l ^ c.a j)
def IsAdmissibleWindow {F : Fld} (v : Win F) : Prop := ∀ᶠ j in (c.b.U : Filter ℕ), c.c₀ * c.X j ≤ (v j).p.1 ∧ (v j).p.1 ≤ c.X j
def most (F : Fld) : Filter (Win F) := Most c.b F c.S.et ⊓ 𝓟 {v | c.IsAdmissibleWindow v}
abbrev LocalConeData := c.lk c.S
def Side (μ : ℕ → ℕ) : Prop := ∀ j, μ j ∣ l ^ c.a j
def ForAllLargeIndexSets (p : ExponentialSizeIndexSets c.b → Prop) : Prop := ∃ ι₀ : ExponentialSizeIndexSets c.b, ∀ ι : ExponentialSizeIndexSets c.b, ι.Lil (fun j => card (ι₀.ι j)) → p ι
structure Kind where
  R : Type
  [fin : Fintype R]
  [dec : DecidableEq R]
  θ : ∀ j, (ℂ ≃+* ℂ) → (ℂ ≃+* ℂ) → Matrix R R (c.Zn j)
attribute [instance] Kind.fin Kind.dec
variable {c}
def Kind.gal (T : c.Kind) (p : ∀ j, c.S.P j) : c.Λ.LetterFamily T.R → c.Λ.LetterFamily T.R := Lt.lin fun j => T.θ j (c.γ j (p j))⁻¹ (c.γ j (p j))⁻¹
def Kind.fr (T : c.Kind) (v : Win c.F) : c.Λ.LetterFamily T.R → c.Λ.LetterFamily T.R := Lt.lin fun j => T.θ j (c.φ j (v j)) 1
structure Car (ι : ExponentialSizeIndexSets c.b) (T : c.Kind) (rd : c.Λ.LetterFamily T.R → c.W₀.S.X ι) where
  y₂ : c.Λ.LetterFamily T.R → c.W.S.X ι
  y : c.Λ.LetterFamily T.R → c.W.S.X ι
  on₂ : c.W.S.PointsFollowRenamings (c.W.K c.S.et ι) y₂
  on : c.W.S.PointsFollowRenamings (c.W.K c.S.et ι) y
  inf : ∀ Z, Lt.Uni Z → (c.LocalConeData.φ ι).In (fun p => rd (T.gal p Z)) ∧ c.LocalConeData.red (y₂ Z) = (c.LocalConeData.φ ι).fam fun p => rd (T.gal p Z)
  fin : ∀ᶠ v in c.most c.F, ∀ Z, Lt.Uni Z → c.W.red v (y Z) = c.W.red v (y₂ (T.fr v Z))
def Seed (ι : ExponentialSizeIndexSets c.b) (T : c.Kind) (rd : c.Λ.LetterFamily T.R → c.W₀.S.X ι) : Prop := ∃ Z, Lt.Uni Z ∧ ∃ y₂ ∈ c.W.K c.S.et ι, ∃ y ∈ c.W.K c.S.et ι,
  c.LocalConeData.red y₂ = (c.LocalConeData.φ ι).fam (fun p => rd (T.gal p Z)) ∧ ∀ᶠ v in c.most c.F, ∃ g : c.Λ.LetterPermutations,
    (∀ᶠ j in (c.b.U : Filter ℕ), Lt.mv g Z j = T.fr v Z j) ∧ c.W.red v y = c.W.red v (c.W.S.ren (c.Λ.π g) y₂)
abbrev cells (ι : ExponentialSizeIndexSets c.b) (T : c.Kind) (μ : ℕ → ℕ) (Z : c.Λ.LetterFamily T.R) : c.W₀.S.X ι := c.W₀.S.pt ι (Lt.cell₃ μ Z)
variable (c)
def four {S : Type} [CommRing S] (g g' : Matrix (Fin n) (Fin n) S) :
    Matrix ((Unit ⊕ Fin n) ⊕ (Fin n × Fin n) ⊕ Fin n × Fin n) ((Unit ⊕ Fin n) ⊕ (Fin n × Fin n) ⊕ Fin n × Fin n) S :=
  fromBlocks (fromBlocks 1 0 0 g) 0 0 (fromBlocks (g ⊗ₖ g) 0 0 (g ⊗ₖ g'))
abbrev K4 : c.Kind := { R := _, θ := fun _ s s' => four (D.r _ s⁻¹).1 (D.r _ s'⁻¹).1 }
def Descent : Prop := ∀ μ, c.Side μ → c.ForAllLargeIndexSets fun ι => Seed ι c.K4 (cells ι _ μ)
end Cx

end PeriodBoundConeSystems
