import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Limit
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.LocalFactors
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Coinvariants
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.FiniteOrderValues
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.Join
open Z Mix Filter Ultra
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {star : Bool} {K : LimitField p} {T : Set (Place p)}
variable {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W]

variable (B) in
theorem eps_toC_gal (g : GQ) {L : Leg p} (s) : L.A.eps.toC (L.A.gal s) = algebraMap ℚ_[p] ℂ_[p] (ArtinSoluble.eps p (B.dec g s) : ℤ_[p]) := by
  change algebraMap (Qp p) ℂ_[p] (L.A.eps _).1 = _
  rw [L.A.eps_gal, B.eps_dec]; rfl

theorem multi_congr {ι R N : Type} [Fintype ι] [CommRing R] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [AddCommGroup N] [Module R N]
    (E : MultilinearMap R M N) {S : ∀ i, Submodule R (M i)} (h : ∀ x i, x i ∈ S i → E x = 0) {x y : ∀ i, M i} (k : ∀ i, x i - y i ∈ S i) : E x = E y := by
  have : LinearOrder ι := .lift' _ (Fintype.equivFin ι).injective
  simpa [sub_eq_zero] using (E.map_sub_map_piecewise x y .univ).trans (Finset.sum_eq_zero fun i _ => h _ i (by simpa using k i))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {g : ι → GQ} {L : ι → Leg p} (z : P.Roots p)

open Classical in
variable (t star g L) in
def IsGlobal (G : Subgroup GQ) (R : Subring ℂ_[p]) (u : (GQ → ℤ) → ℂ_[p]) : Prop := ∀ S, IsLev p G S →
  ∃ μ : (∀ i, Rec.Pole p (Fin (L i).m)) → (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
    (∀ a f, IsFn G S f → (∀ r : ℝ, (∀ x ∈ G, ‖f x‖ ≤ r) → ‖μ a f‖ ≤ r) ∧ ((∀ x ∈ G, f x ∈ R) → μ a f ∈ R)) ∧
    ∀ χ k (ψ : ∀ i, Rec.Char p (L i).𝒢) (l : ∀ i, Rec.Emb p (L i).K → ℤ) (j : ι → ℤ), Z.IsChar G S χ → IsAlg B G χ k → t.Crit k →
      (∀ i (s : (L i).K.fixingSubgroup), (ψ i).toC ((L i).A.gal s) = (if B.inducedPlace (g i) ∈ B.P star then ArtinSoluble.C.cyc p / χ else χ) (B.loc (g i) s)) →
      (∀ i, (L i).Crit (ψ i) (l i)) → Flip.pair (μ · χ) (fun i => (L i).vec z (ψ i) (l i) (j i)) = u k * t.val G S (B.P star) χ

variable (hL : ∀ i, (L i).IsAt t star (fixedGrp K) (g i)) {inc : ∀ i, (L i).𝒢 →ₜ* Cl K.toSubgroup T}
  (hi : ∀ i s, inc i ((L i).A.gal s) = toCl _ T ⟨B.dec (g i) s, ((hL i).field s).1 s.2⟩)
include z hi

end ArtinSoluble.C.Zeta.Flip.Join
