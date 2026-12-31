import GaussianModel.SteinbergRankThree.Frobenius.LocalInequality.ConstantWeightLattices

namespace SteinbergRankThree.Frobenius
open Filter Topology Unif
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p} {M : Type} [CommMonoid M] [MulDistribMulAction ϖ.group M]
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [PartialOrder C] [IsOrderedAddMonoid C] [IsOrderedModule ℝ C] {H ξ ζ : C}
  {J O : Subgroup ϖ.group} {T : Multiset ϖ.group} {X Y : M} {r r' c : ℝ}

structure Steps where
  s : ℕ → ℝ
  pos (i) : 0 < s i
  tendsto : Tendsto s atTop (𝓝 0)

variable (M) in
abbrev Diff := Additive (Algebra.GrothendieckGroup M)

def Diff.of (X : M) : Diff M := .ofMul (Algebra.GrothendieckGroup.of X)

@[simp] theorem Diff.of_mul (X Y : M) : of (X * Y) = of X + of Y := by simp only [of, map_mul, ofMul_mul]

@[simp] theorem Diff.of_pow (X : M) (n : ℕ) : of (X ^ n) = n • of X := by simp only [of, map_pow, ofMul_pow]

@[simp] theorem Diff.of_one : of (1 : M) = 0 := by simpa using of_pow (1 : M) 0

variable (ϖ) in
def seq (X : ℕ → M) (g : ϖ.group) (i : ℕ) : Diff M := .of (g • X i)

@[simp] theorem seq_one : seq ϖ (1 : ℕ → M) = 0 := by funext g i; simp [seq]

@[simp] theorem seq_mul (X Y : ℕ → M) : seq ϖ (X * Y) = seq ϖ X + seq ϖ Y := by funext g i; simp [seq]

namespace CalculusWithRadius
variable (𝒦 : CalculusWithRadius ϖ M H) (u : Steps) {x y : ϖ.group → ℕ → Diff M}

def cone : AddSubmonoid (Diff M) where
  carrier := {a | ∃ X Y, 𝒦.AttainsLE X Y ∧ .of Y - .of X = a}
  zero_mem' := ⟨1, 1, .refl _, sub_self _⟩
  add_mem' := by rintro _ _ ⟨X, Y, a, rfl⟩ ⟨X', Y', b, rfl⟩; exact ⟨_, _, a.mul b, by simp only [Diff.of_mul]; abel⟩

variable {𝒦 u}

variable (𝒦 u)

end CalculusWithRadius
end
end SteinbergRankThree.Frobenius
