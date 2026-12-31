import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LeafwiseExact

namespace SteinbergRankThree.Hodge

open GaussianFoundations GaussianFoundations.Galois Maass Filter Finset Family Picard.Modules Picard.Modules.Flat

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {κ : ℕ → ℝ} {Y Y' L L' : ℕ → Sys Ω} {Q R : ℕ → Set Site} {f g : Copy V}

theorem Sheaf.mul_right_comm (X : Sheaf V) (f g : Copy V) : (X.mul f).mul g = (X.mul g).mul f := by
  simp only [mul_mul, ← Copy.mul_def, mul_comm]

theorem Copy.Off.union (o : f.Off Q) (d : ∀ n, Disjoint (R n) (f.sites n)) : f.Off fun n => Q n ∪ R n := ⟨o.pos, fun n => (o.disjoint n).union_left (d n)⟩

variable (V) in
structure Setting where
  copy : Copy V
  (ω price : ℕ → ℝ)
  pos (n) : 0 < ω n
  nonneg (n) : 0 ≤ price n

namespace Setting

variable (s : Setting V) (X : Sheaf V)

def null (n : ℕ) : Ω.Sub Unit := minimiser V.const (s.price n) ((X.mul s.copy).source n) ((X.mul s.copy).kernel n)

def top (n : ℕ) (X : Sheaf V) : Ω.Sub Unit := (X.mul s.copy).top n

def bot (n : ℕ) (X : Sheaf V) : Ω.Sub Unit := (X.mul s.copy).low n ⊔ s.null X n

variable (κ) in
def unit : ℕ → ℝ := s.ω * (κ * s.copy.rank)

variable (𝓕 κ) in
def Suits : Prop := (X.mul s.copy).Realised 𝓕 (κ * s.copy.rank) s.ω (s.null X)

variable {s X}

variable (s)

variable {α ι β : Type} [Fintype α] [Fintype ι] [Fintype β] (x : Spot V α ι β)

variable {x} (o : s.copy.Off x.sites) (r : ∀ i, s.Suits 𝓕 κ (x.all i))

variable (p : ∀ n, 0 < κ n)
include o r p

variable (d : g.Off fun n => x.sites n ∪ s.copy.sites n) (r₁ : ∀ i, s.Suits 𝓕 (κ * g.rank) ((x.all i).mul g)) (l : 𝓕.Mild L) (l' : 𝓕.Mild L')
  (e : 𝓕.Equivalent (L * L') g.sys) (h : ∀ η > 0, ∃ q, 𝓕.IsProductOfWidth η q ∧ x.Acyclic 𝓕 κ (s.copy.sys * (L' * q)))
include d r₁ l l' e h

end Setting

end

end SteinbergRankThree.Hodge
