import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.ApproximateMatching
import GaussianModel.AllRanks.Transport.Matching
import GaussianModel.AllRanks.Transport.GenericPoints

noncomputable section

namespace FormsAsCovers.Sheaf.Pigeon

open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Grand Grand.Transport Finset
open Grand.Variety (Consts excess IsGeneric Ray)
open scoped Polynomial Pointwise

variable {K F β : Type} [OpField K] [OpField F] [Consts K F] [Fintype β] {N V W : Set F} {n z D D' e : ℕ} {μ δ ε : ℝ}

variable (K F) in
structure Points where
  Ω : Type
  Ω' : Type
  [field : OpField Ω]
  [field' : OpField Ω']
  [algebra : Algebra ℚ Ω]
  j : K →ₒ Ω
  p : ℕ → F →ₒ Ω
  generic : IsGeneric j p
  i : Ω →ₒ Ω'
  ρ : F →ₒ Ω'

namespace Points
attribute [instance] field field' algebra
variable (P : Points K F)

instance : CharZero (Op (lin P.Ω)) := charZero_of_injective_ringHom ((toOp P.Ω).toRingHom.comp (algebraMap ℚ _)).injective

inductive Comb (W : Set F) : (ℕ → P.Ω) → P.Ω' → Prop
  | zero : Comb W 0 0
  | add {x y x' y'} : Comb W x y → Comb W x' y' → Comb W (x + x') (y + y')
  | term {t} (a) : t ∈ W → Comb W (P.p · t * a) (P.ρ t * P.i a)

variable {P}

theorem Comb.sum {α : Type} (s : Finset α) {x : α → ℕ → P.Ω} {y : α → P.Ω'} (h : ∀ a, P.Comb W (x a) (y a)) : P.Comb W (fun v => ∑ a ∈ s, x a v) (∑ a ∈ s, y a) := by
  classical
  induction s using Finset.induction with
  | empty => exact .zero
  | insert a s n ih => simp only [sum_insert n]; exact (h a).add ih

theorem Comb.mul {S : Set Site} {x y s l} (h : P.Comb W x y) (m : s ∈ N) (o : ∀ t ∈ W, Lies S t) (k : Lies Sᶜ l) :
    P.Comb (N * W) (fun v => P.p v s * l * x v) (P.ρ s * P.i l * y) := by
  induction h with
  | zero => simpa using! .zero
  | add _ _ a b => simpa [mul_add] using! a.add b
  | @term t a w =>
    have p v := (Lies.apart ((P.p v).lies_iff.2 (o t w)) k disjoint_compl_right).commute.left_comm a
    have q := (Lies.apart (P.ρ.lies_iff.2 (o t w)) (P.i.lies_iff.2 k) disjoint_compl_right).commute.left_comm (P.i a)
    simpa [mul_assoc, p, q] using Comb.term (P := P) (l * a) (Set.mul_mem_mul m w)

end Points
end FormsAsCovers.Sheaf.Pigeon
