import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch.Subquotients
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.TightSubspaces
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.TupleHulls
import GaussianModel.SteinbergRankThree.Picard.Modules.BranchesRoots

namespace SteinbergRankThree.Picard.Modules.Count

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter

noncomputable section

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {Q C E : ℕ → Pair Ω} {X Y : ℕ → Sys Ω} {x e : ℕ → Four Ω} {S : ℕ → Set Site}
  {N A : ℕ → Ω.Sub Unit}

variable (V) in
structure Four.Over (x : Four Ω) : Prop where
  source : V.const x.source
  kernel : V.field x.kernel
  top : V.const x.top
  bot : V.const x.bot
  pos : 0 < exc x.source x.kernel

theorem Four.Over.congr {x y : Four Ω} (h : x.Over V) (e : x.pair = y.pair) : y.Over V := by
  obtain ⟨g, rfl⟩ := Quotient.exact e
  obtain ⟨_, _, _, _, _⟩ := h
  constructor <;> simpa

def twist : (ℕ → Sys Ω) →* ℕ → Pair Ω := Pair.of.compLeft ℕ

def whole : (ℕ → Pair Ω) →* ℕ → Sys Ω := Pair.whole.compLeft ℕ

@[simp] theorem twist_apply (n) : twist X n = .of (X n) := rfl

@[simp] theorem whole_apply (n) : whole Q n = Pair.whole (Q n) := rfl

@[simp] theorem whole_twist : whole (twist X) = X := by ext; simp

abbrev pairs (x : ℕ → Four Ω) (n : ℕ) : Pair Ω := (x n).pair

variable (𝓕) in
structure IsMildOverVariety (Q : ℕ → Pair Ω) : Prop where
  «over» (n) {y : Four Ω} : Q n = y.pair → y.Over V
  mild : 𝓕.Mild (whole Q)

theorem IsMildOverVariety.mul (q : IsMildOverVariety 𝓕 Q) (e : IsMildOverVariety 𝓕 E) : IsMildOverVariety 𝓕 (Q * E) := by
  refine ⟨fun n z => ?_, map_mul whole Q E ▸ q.mild.mul e.mild⟩
  obtain ⟨x, y, S, -, a, b, h, k⟩ := Pair.exists_two (Q n) (E n)
  have p := q.over n h.symm; have r := e.over n k.symm
  rw [Pi.mul_apply, ← h, ← k, Pair.pair_mul a b]
  exact Four.Over.congr ⟨Class.inf _ p.1 r.1, Class.sup _ p.2 r.2, Class.inf _ p.3 r.3, Class.sup _ p.4 r.4,
    (mul_pos p.5 r.5).trans_eq (excess_inf_sup_of_on_compl₂ a.1 a.2 b.1 b.2).symm⟩

variable [Complete Ω] [V.HasWidths]

@[simps] def cut (g : Copy V) (N : ℕ → Ω.Sub Unit) (n : ℕ) : Four Ω := ⟨g.source n, g.kernel n, ⊤, N n⟩

end

end SteinbergRankThree.Picard.Modules.Count
