import ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Layers
import ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Lifting
import ArtinConjecture.SolubleLayers.TwistPolynomials.Ample

noncomputable section

namespace ArtinSoluble.G.Can.BundledLayer
open R Charts Setting Matrix
open TwistRankBound (Sp)

variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {Q : Finset D.Probe} {χ : C.UnitValuedFunctions} {M B L : BundledLayer D}

theorem step_prime (st : Step D B.U L.U) : (L.U.toSubgroup.relIndex B.U).Prime := by
  rcases st.degree with ⟨a, b⟩ | h
  · rw [a, b, Fld.relIndex_Kω]; exact Nat.prime_two
  · rw [h]; exact hp.1

variable (M L χ) in
def IsLimit (G : Pair (Q × L.Gal) C.Ω) : Prop := ∃ (ψ : C.UnitValuedFunctions) (S : Sp C.Ω C.Ω) (P₀ P : Pair (Q × L.Gal) C.Ω),
  C.IsTwist L.U ψ ∧ General (rk D L.U) P₀ ∧ (∀ t, pminor (P₀ t) = L.poly Q ψ t) ∧ (∀ t, pminor (P t) = L.poly Q ψ t) ∧
    (diff P).rank ≤ rk D L.U ∧ (∀ t, S.M (P t) (G t)) ∧ ∀ N : BundledLayer D, M.U ≤ N.U → N.U ≤ L.U →
      C.Reg N.U ψ ∧ (∀ z, C.Through N.U ψ (N.pl Q z)) ∧ ∀ t J, S.R (N.poly Q ψ t J) (N.poly Q χ t J)

variable {G : Pair (Q × B.Gal) C.Ω}

theorem IsLimit.poly (h : IsLimit χ M B G) (le : M.U ≤ B.U) (t) : pminor (G t) = B.poly Q χ t := by
  obtain ⟨ψ, S, P₀, P, -, -, -, e, -, m, H⟩ := h
  exact funext fun J => ((m t).pminor J).unique ((H B le le_rfl).2.2 t J) (by rw [e])

end ArtinSoluble.G.Can.BundledLayer
