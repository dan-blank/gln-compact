import Functoriality.SmallRank.Statements.SymplecticTransfer.PrimitiveLocalHypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Pointwise
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ) (𝔣 : Fam n v)
def Can (x : M.G) : Prop := ∃ y, IsNilpotent ((M.pr y).val - 1) ∧ x = y * y
def can (u : Sp n (Fv F v)) : M.G := Classical.epsilon fun x => M.pr x = u ∧ Can M x
def IsGam (x : M.G) (c : ℂ) : Prop := ∃ a, (x = M.mt a ∧ c = M.γψ a.val.det) ∨
  (x = M.zz * M.mt a ∧ c = -M.γψ a.val.det)
def StMod (n : ℕ) (v : Pl F) : Prop :=
  (∀ (lam l₁ l₂ μ : Fin n → ℤ), ∃ c, IsMod (localUnipotentRadicalSp v lam ⊓ parabolicSp v l₁ ⊓ leviSp v l₂) (mS (tμ n v μ)) c ∧
    (c : ℝ) ^ 2 = ∏ a, ∏ b, if wtL lam b < wtL lam a ∧ wtL l₁ b ≤ wtL l₁ a ∧ wtL l₂ a = wtL l₂ b then
      qv v ^ (-(wtL μ a - wtL μ b) * (if b = a.swap then 2 else 1)) else 1) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : ι → ℤ) (t : GL ι (Fv F v)),
    t.val = diagonal (fun a => (unif v ^ μ a).val) → ∃ c, IsMod (unipotentRadicalGL μ (Fv F v)) t c ∧
      (c : ℝ) = ∏ a, ∏ b, if μ b < μ a then qv v ^ (-(μ a - μ b)) else 1
abbrev Fam.Ch := Fin 𝔣.β.r → ℤ
def Fam.Reg (l : 𝔣.Ch) : Prop := ∀ i j, l i + l j ≠ 0 ∧ (i ≠ j → l i ≠ l j)
def Fam.up (l : 𝔣.Ch) : Fin n → ℤ := fun a => l (𝔣.β.blk a)
def Fam.rhoL (l : 𝔣.Ch) (i : Fin 𝔣.β.r) : ℂ :=
  ((∑ a ∈ Finset.univ.filter fun a => 𝔣.β.blk a ≠ i,
    ((l i - 𝔣.up l a).sign + (l i + 𝔣.up l a).sign) +
    (l i).sign * (Fintype.card (𝔣.β.B i) + 1) : ℤ) : ℂ) / 2
def Fam.cof (x : ∀ i, (𝔣.δ i).V) : 𝔣.Y →ₗ[ℂ] ℂ := PiTensorProduct.lift
  ((MultilinearMap.mkPiAlgebra ℂ _ ℂ).compLinearMap fun i => (𝔣.δ i).ip (x i))
abbrev Fam.S (l l' : 𝔣.Ch) : Subgroup (Sp n (Fv F v)) := localUnipotentRadicalSp v (𝔣.up l') ⊓ localUnipotentRadicalSp v (-𝔣.up l)
def Fam.Far (l l' : 𝔣.Ch) (X : ℝ) (z : 𝔣.Z) : Prop := ∀ a b, wtL l b < wtL l a → wtL l' a < wtL l' b →
  X ≤ (wtL z a - wtL z b).re
def Fam.Adj (i j : Fin 𝔣.β.r) (l l' : 𝔣.Ch) : Prop := 𝔣.Reg l ∧ 𝔣.Reg l' ∧
  (∀ a b, l a < l b ↔ l' a < l' b) ∧ (0 < l i + l j ↔ l' i + l' j < 0) ∧
  ∀ a b, s(a, b) ≠ s(i, j) → (0 < l a + l b ↔ 0 < l' a + l' b)
def Fam.l0 (du : Bool) : 𝔣.Ch := fun i => if du then -((i : ℤ) + 1) else (𝔣.β.r : ℤ) - i
end loc
def GeometricObligation : Prop := InGeo
end SymplecticTransfer
