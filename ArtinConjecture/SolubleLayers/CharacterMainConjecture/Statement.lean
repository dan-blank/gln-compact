import ArtinConjecture.SolubleLayers.CharacterMainConjecture.StatementOrdinary
import ArtinConjecture.SolubleLayers.ZetaCocycles.StatementFlipped
import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisFormsDefs

noncomputable section
namespace ArtinSoluble.C
open Z Filter Topology Lines

variable {p : ℕ} [Fact p.Prime] {B : Base p} {L : LimitField p} {ν : Type} [Fintype ν] [DecidableEq ν]

variable (F : Flip B) (τ : GQ) (V : MatRep L.toSubgroup ν (PadicAlgCl p)) (S : Set (Place p))

structure IsInduced (π : ℕ → Form) (ρ : MatRep L.toSubgroup ν (PadicAlgCl p)) (χ : Twist L) (α : Form)
    (ψ : GQ → ℂ_[p]) : Prop where
  mu : ∀ g ∈ L, (p : ℤ_[p]) ∣ eps p g - 1
  isPadicAvatar₃ : α.IsPadicAvatar B.ι ψ
  ind : ∀ᶠ m in NatHyperfilter, (π m).IsInd α ∧ (π m).N = Fintype.card ν
  basis : ∃ s : ν → L.toSubgroup, ∀ g i j, (ρ g i j : ℂ_[p]) = Set.indicator α.G ψ (toAbsoluteGalois p ↑((s i)⁻¹ * g * s j))
  pro_ψ : ∀ g ∈ α.G, ‖ψ g - 1‖ < 1
  pro_χ : ∀ g, ‖(χ g : PadicAlgCl p) - 1‖ < 1
  centre : ∀ g ∈ F.embeddingsOver₂ τ, ∀ i ∈ α.wt g, ∀ j ∈ α.wt (Qb.conj * g), (i + j : ℤ) + B.wt χ g + B.wt χ (Qb.conj * g) = 1

structure BigChar (M : LimitField p) (S : Set (Place p)) where
  A : Type
  [ring : CommRing A]
  [cnl : CA.IsCNL A]
  [alg : Algebra ℤ_[p] A]
  ρ : MatRep M.toSubgroup Unit A
  rep : ρ.IsRep A S

attribute [instance] BigChar.ring BigChar.cnl BigChar.alg

end ArtinSoluble.C
