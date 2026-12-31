import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

instance D_neZero_pow (n : ℕ) : NeZero (p ^ n) :=
  ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩

def D1_Cut : Prop := ∃ e : ℚ_[p] → ℂ_[p], IsAddCharWithIntegerKernel p e

def AddCharIntegerKernelFacts : Prop :=
  ∀ e : ℚ_[p] → ℂ_[p], IsAddCharWithIntegerKernel p e →
    e 0 = 1 ∧ (∀ x, e x ≠ 0) ∧ (∀ x, ‖e x‖ = 1) ∧ (∀ x, e (-x) = (e x)⁻¹) ∧
    ∀ (n : ℕ) (x : ℚ_[p]), ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1 →
      ∑ j ∈ Finset.range (p ^ n), e ((j : ℚ_[p]) * x) =
        if ‖x‖ ≤ 1 then ((p ^ n : ℕ) : ℂ_[p]) else 0

def TopologicalExistenceClaim : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (S : Set X), IsClopen S →
    ∃ f : LocallyConstant X ℂ_[p], IsInd p f S

def LocallyConstantHasLevel : Prop :=
  ∀ (ι : Type) [Fintype ι] (Y : Type) (f : LocallyConstant (Lat p ι) Y), ∃ n, Lev p f n

def ExistsLevelCharacters : Prop :=
  ∀ e : ℚ_[p] → ℂ_[p], IsAddCharWithIntegerKernel p e → ∀ (ι : Type) [Fintype ι] (n : ℕ) (δ : ι → ZMod (p ^ n)),
    ∃ χ : LocallyConstant (Lat p ι) ℂ_[p], (∀ x, χ x =
      e ((∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) / (p : ℚ_[p]) ^ n)) ∧
      χ 0 = 1 ∧ ∀ x y, χ (x + y) = χ x * χ y

def LevelFourierExpansion : Prop :=
  ∀ e : ℚ_[p] → ℂ_[p], IsAddCharWithIntegerKernel p e → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Dist p (Lat p ι)) (n : ℕ)
    (g : LocallyConstant (Lat p ι) ℂ_[p]), Lev p g n →
    ∀ χ : (ι → ZMod (p ^ n)) → LocallyConstant (Lat p ι) ℂ_[p],
    (∀ δ x, χ δ x =
      e ((∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) / (p : ℚ_[p]) ^ n)) →
    μ g = ∑ δ, (((p : ℂ_[p]) ^ (Fintype.card ι * n))⁻¹ *
      ∑ y : ι → ZMod (p ^ n), g (fun i => (((y i).val : ℕ) : ℤ_[p])) *
        e (-(∑ i, (((δ i).val : ℕ) : ℚ_[p]) * (((y i).val : ℕ) : ℚ_[p])) / (p : ℚ_[p]) ^ n)) *
      μ (χ δ)

end
end AbsoluteGrothendieck.SecondMomentDistributions
