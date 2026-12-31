import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.KroneckerCycle
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.HaarCosetSums
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.Exponentials
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.Main
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.LogarithmZeros
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TowerExistence
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TateModules
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Conjugation
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Field
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.ProductDisc
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Cauchy

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.ThetaClass
open NumberField IsDedekindDomain Filter Topology Matrix
open Z.K hiding Pl emb psi
variable {k F n : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Fintype n] [DecidableEq n]
  {p : ℕ} [Fact p.Prime]
  {ι κ : Type} [Fintype ι] {X : CMTypeData k p} {B : P.Boundary p ℂ_[p]} {f₀ : ℕ} [Field κ] [Fintype κ] [CharP κ p]
  {T : FlipDat X B f₀} {L : P.Cover B f₀ κ} {cs : FlipCst k p ℂ_[p] f₀}
  (K : ι → IntermediateField ℚ_[p] (PadicAlgCl p)) [∀ i, FiniteDimensional ℚ_[p] (K i)] (j : ∀ i, F →+* K i) (side : ι → Bool)
  (cx : ∀ i, Rec.Emb p (K i) → F →+* ℂ) {d : ℕ} (Φ : Fin d → F →+* ℂ) (w₁ w₂ : Pl k)

variable (T cs) in
structure Setup : Prop where
  c_id : ∀ x, T.c x = x
  hcx : ∀ i τ x, X.ι (cx i τ x) = τ (j i x)
  inj : Function.Injective (Sigma.uncurry cx)
  onto : ∀ σ u, (∃ r, res k σ = T.τ u r) ↔ ∃ i τ, side i = u ∧ cx i τ = σ
  mixed : ∀ σ, (∃ w ∈ (T.cm cs 0).mixed, Induces X.ι σ w) ↔ ∃ u r, σ = T.τ u r
  place : ∀ i, ∃ v ∈ ov F (T.cm cs 0).mixed, (v ∈ ov F X.conn ↔ side i) ∧ ∀ x y, ‖j i x‖ ≤ ‖j i y‖ ↔ v.valuation F x ≤ v.valuation F y
  leg : ∀ v ∈ ov F (T.cm cs 0).mixed, ∃ i, (v ∈ ov F X.conn ↔ side i) ∧ ∀ x y, ‖j i x‖ ≤ ‖j i y‖ ↔ v.valuation F x ≤ v.valuation F y
  mem : ∀ s, res k (Φ s) ∈ (T.cm cs 0).Φ
  bij : Function.Bijective (Sum.elim Φ fun s => ComplexEmbedding.conjugate (Φ s))
  conn : (T.cm cs 0).conn = X.conn ∪ (T.cm cs 0).mixed
  finite : (ov F X.conn).Finite
  h₁ : w₁ ∉ (T.cm cs 0).conn
  h₂ : w₂ ∈ X.conn \ (T.cm cs 0).mixed

variable {K j side cx Φ w₁ w₂}

namespace Setup
open Classical
variable (S : Setup T cs K j side cx Φ w₁ w₂) (β : Module.Basis n k F)
include S

theorem near {M} {x x' : F × F} (h : Cong X.conn (T.cm cs 0).mixedᶜ M x x') :
    Zeta.Near (ov F (T.cm cs 0).conn)ᶜ M x.1 x'.1 ∧ Zeta.Near (ov F (X.conn \ (T.cm cs 0).mixed)) M x.2 x'.2 := by
  rw [S.conn]
  exact ⟨fun v m => by simpa only [sl, if_neg (not_or.1 m).1] using h v (not_or.1 m).2, fun v m => by simpa only [sl, if_pos m.1] using h v m.2⟩

end Setup

end ArtinSoluble.C.Zeta.Flip.ThetaClass
