import GaussianModel.Foundations.Categories.Frames.WordSequences
import GaussianModel.Foundations.Categories.Frames.DirectSums

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Function Filter Topology Statement Bridge
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L L' : Lin} [World L]
  [World L'] {ξ : ℕ → ℝ} {Λ : LimitCategory (fun _ => C) ξ} (Ω : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) L')
  {κ I : Type} [Finite κ] (K : Completion C L) (N : Set Site) (t : Words C) {V V' : ConstSeq fun _ => C} {s : Site}

variable {Ω K N t}

section
variable {l : ℕ → List (Letter C)} {c : ∀ n, Chart L (V.obj n ⊗ word (factor C) (t n))} {d : Chart L' (Λ.strict.obj (V ⊗ t.obj))}
  (o : ∀ n, Over K N (l n) (c n)) (h : Converges Ω c d)

include h in
theorem Converges.on {S} (o : ∀ n (X : SumSubobject _ κ), On S (c n (push (β_ _ _).hom (up _ X)))) (b : Spectator (Λ.strict.obj t.obj)) (X : SumSubobject _ κ) :
    On S (d (Pad.right b X)) := (Λ.exists_sumTo X).elim fun _ x => Ω.on_of_to (h.to_pad (.right b) x) fun n => o n _

end

variable (Λ K t) [Sheaves L'] {A : I → L'.Sub Unit} (σ : Sections Ω.constants A)

def Thin : Prop := ∀ ⦃κ : Type⦄ [Finite κ] (k) ⦃G : L'.Sheaf κ⦄, σ.Dom G →
  ∃ X, Ω.To X (σ.Γ k G) ∧ ∀ n, Neutral (X n) ∧ ∃ l, K.Has l (X n) ∧ ∀ a ∈ l, a.1 ∈ σ.sites → a ∈ (t n).1

variable {K t σ}

end GaussianFoundations.Cat.Frames
