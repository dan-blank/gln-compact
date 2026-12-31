import Functoriality.SmallRank.Statements.SymplecticTransfer.PrimitiveLocalHypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Pointwise
set_option linter.unusedSectionVars false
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
def IsGenuineInducedSection (l : 𝔣.Ch) (z : 𝔣.Z) (f : M.G → 𝔣.Y) : Prop := (∀ x, f (M.zz * x) = -f x) ∧
  (∀ b p x, 𝔣.β.HasLeviComponent b p → (∀ i j, 𝔣.β.blk i ≠ 𝔣.β.blk j → p.val i j = 0) → f (M.mt p * x) =
    (M.γψ p.val.det * ∏ i, (‖(b i).val.det‖ : ℂ) ^ (z i + 𝔣.rhoL l i)) •
      PiTensorProduct.map (fun i => (𝔣.δ i).π (b i)) (f x)) ∧
  (∀ u ∈ localUnipotentRadicalSp v (𝔣.up l), ∀ x, f (can M u * x) = f x) ∧ IsOpen {k : M.K' | ∀ x, f (x * M.s k) = f x}
def GSp (l : 𝔣.Ch) (z : 𝔣.Z) : Submodule ℂ (M.G → 𝔣.Y) := Submodule.span ℂ {f | IsGenuineInducedSection M 𝔣 l z f}
def IsFlatGenuineSection (l : 𝔣.Ch) (f : 𝔣.Z → M.G → 𝔣.Y) : Prop := (∀ z, IsGenuineInducedSection M 𝔣 l z (f z)) ∧
  ∀ z z' x, M.pr x ∈ Kv n v → f z x = f z' x
def Fam.cof (x : ∀ i, (𝔣.δ i).V) : 𝔣.Y →ₗ[ℂ] ℂ := PiTensorProduct.lift
  ((MultilinearMap.mkPiAlgebra ℂ _ ℂ).compLinearMap fun i => (𝔣.δ i).ip (x i))
abbrev Fam.S (l l' : 𝔣.Ch) : Subgroup (Sp n (Fv F v)) := localUnipotentRadicalSp v (𝔣.up l') ⊓ localUnipotentRadicalSp v (-𝔣.up l)
def IsIntertwiningIntegral (l l' : 𝔣.Ch) (D : ℂ) (f g : M.G → 𝔣.Y) : Prop := ∀ x y,
  Integrable (fun u : 𝔣.S l l' => 𝔣.cof y (f (can M u.1 * x))) (normalizedHaar _ {u | u.1 ∈ Kv n v}) ∧
  D * ∫ u : 𝔣.S l l', 𝔣.cof y (f (can M u.1 * x)) ∂normalizedHaar _ {u | u.1 ∈ Kv n v} = 𝔣.cof y (g x)
def Fam.Far (l l' : 𝔣.Ch) (X : ℝ) (z : 𝔣.Z) : Prop := ∀ a b, wtL l b < wtL l a → wtL l' a < wtL l' b →
  X ≤ (wtL z a - wtL z b).re
def IsRationalIntertwiner (l l' : 𝔣.Ch) (D : 𝔣.Z → ℂ) (A : 𝔣.Z → (M.G → 𝔣.Y) →ₗ[ℂ] (M.G → 𝔣.Y)) : Prop :=
  LocalFactorsTheory.Laurent (qv v) D ∧ NonzeroOnDiagonalLines D ∧
  (∀ z f, IsGenuineInducedSection M 𝔣 l z f → IsGenuineInducedSection M 𝔣 l' z (A z f) ∧ ∀ x, A z (rt x f) = rt x (A z f)) ∧
  (∀ f, IsFlatGenuineSection M 𝔣 l f → ∃ (m : ℕ) (ρ : Fin m → 𝔣.Z → ℂ) (f' : Fin m → 𝔣.Z → M.G → 𝔣.Y),
    (∀ j, LocalFactorsTheory.Laurent (qv v) (ρ j) ∧ IsFlatGenuineSection M 𝔣 l' (f' j)) ∧ ∀ z, A z (f z) = ∑ j, ρ j z • f' j z) ∧
  ∃ X : ℝ, ∀ z, 𝔣.Far l l' X z → ∀ f, IsGenuineInducedSection M 𝔣 l z f → IsIntertwiningIntegral M 𝔣 l l' (D z) f (A z f)
def Fam.Adj (i j : Fin 𝔣.β.r) (l l' : 𝔣.Ch) : Prop := 𝔣.Reg l ∧ 𝔣.Reg l' ∧
  (∀ a b, l a < l b ↔ l' a < l' b) ∧ (0 < l i + l j ↔ l' i + l' j < 0) ∧
  ∀ a b, s(a, b) ≠ s(i, j) → (0 < l a + l b ↔ 0 < l' a + l' b)
def Fam.l0 (du : Bool) : 𝔣.Ch := fun i => if du then -((i : ℤ) + 1) else (𝔣.β.r : ℤ) - i
def StIrrG : Prop := ∀ l, 𝔣.Reg l → ∃ G : 𝔣.Z → ℂ, LocalFactorsTheory.Laurent (qv v) G ∧ G ≠ 0 ∧ ∀ z, G z ≠ 0 →
  (∀ T : (M.G → 𝔣.Y) →ₗ[ℂ] (M.G → 𝔣.Y), (∀ f, IsGenuineInducedSection M 𝔣 l z f → IsGenuineInducedSection M 𝔣 l z (T f) ∧
    ∀ x, T (rt x f) = rt x (T f)) → ∃ c : ℂ, ∀ f, IsGenuineInducedSection M 𝔣 l z f → T f = c • f) ∧
  ((∀ i, (z i).re = 0) → ∀ W ≤ GSp M 𝔣 l z, IsRightInvariantSpace W → W = ⊥ ∨ W = GSp M 𝔣 l z)
end loc
def GeometricObligation : Prop := InGeo
end SymplecticTransfer
