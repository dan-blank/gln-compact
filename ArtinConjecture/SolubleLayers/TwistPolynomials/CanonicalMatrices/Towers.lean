import ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Layers
import ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Lifting
import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.InductiveStep

noncomputable section

namespace ArtinSoluble.G.Can.BundledLayer
open R Charts Setting Matrix
open TwistRankBound (Sp)

variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {Q : Finset D.Probe} {χ : C.UnitValuedFunctions} {M B L : BundledLayer D}

theorem step_prime (st : Step D B.U L.U) : (L.U.toSubgroup.relIndex B.U).Prime := by
  rcases st.degree with ⟨a, b⟩ | h
  · rw [a, b, Fld.relIndex_Kω]; exact Nat.prime_two
  · rw [h]; exact hp.1

variable {G : Pair (Q × B.Gal) C.Ω}

end ArtinSoluble.G.Can.BundledLayer
