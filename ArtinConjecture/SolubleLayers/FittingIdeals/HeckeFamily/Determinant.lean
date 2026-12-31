import ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Basic
import ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Hypotheses
import ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Statement
import ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Polarisation
import ArtinConjecture.SolubleLayers.FittingIdeals.Slice.StrictCohomology
import ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Blocks

noncomputable section

namespace ArtinSoluble.R

open Polynomial IsLocalRing

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Y : Family D} {ρ ρ' : Det D.GK (ZMod p) Y.𝕋}

namespace HeckeFamilyGluing

variable (Y) in
structure SliceWithRep extends SliceOf Y where
  M : MainRep X

def SliceWithRep.fW (s : SliceWithRep Y) : Y.𝕋W →+* s.M.A := (algebraMap s.X.Λ s.M.A).comp s.f

def SliceWithRep.φ (s : SliceWithRep Y) : Y.𝕋 →+* s.M.A := s.fW.comp (algebraMap _ _)

instance (s : SliceWithRep Y) : IsLocalHom s.fW := RingHom.isLocalHom_comp _ _
instance (s : SliceWithRep Y) : IsLocalHom s.φ := RingHom.isLocalHom_comp _ _

variable (Y) in
structure Slices where
  I : Type
  s : I → SliceWithRep Y
  injW : ∀ a, (∀ i, (s i).fW a = 0) → a = 0

theorem Slices.inj (Z : Slices Y) (a) (h : ∀ i, (Z.s i).φ a = 0) : a = 0 :=
  (FaithfulSMul.algebraMap_eq_zero_iff Y.𝕋 Y.𝕋W).1 (Z.injW _ h)

theorem Slices.eq (Z : Slices Y) {a b} (h : ∀ s : SliceWithRep Y, s.φ a = s.φ b) : a = b :=
  sub_eq_zero.1 (Z.inj _ fun i => by rw [map_sub, h, sub_self])

variable (Y) in
theorem isUnit_two : IsUnit (2 : Y.𝕋) := .of_map (residue _) _ (by
  rw [map_ofNat]
  exact (Ring.two_ne_zero (by rw [ringChar.eq (ResidueField Y.𝕋) p]; exact D.p_ne_two)).isUnit)

end HeckeFamilyGluing

open HeckeFamilyGluing

namespace IsRho

variable (h : IsRho Y ρ)
include h

theorem cont_trace : IsCont Y.𝕋 ρ.trace := (h.cont 1).neg

theorem trace_conjugate_eq_trace_inv (g) : ρ.trace (D.cK g) = ρ.trace g⁻¹ := by rw [Det.trace, h.polarised, Det.trace]

theorem goodFrob {w φ} (k : GoodFrob D w φ) : ρ.poly φ = Y.H w := h.frob w (k.notMem ∘ .inr) k.good k.deep φ k.frob

theorem map_eq {B : Type} [CommRing B] [IsDomain B] [CharZero B] [IsNoetherianRing B] [IsLocalRing B] (f : Y.𝕋 →+* B)
    [IsLocalHom f] {σ : Det D.GK (ZMod p) B} (hc : IsCont B fun g => σ.trace g) (hp : ∀ g, σ.trace (D.cK g) = σ.trace g⁻¹)
    {𝔭} (hi : σ.IrreducibleAt D.cyclotomicCharacterK.ker 𝔭) (hf : ∀ w φ, GoodFrob D w φ → σ.poly φ = (Y.H w).map f) : ρ.map f = σ :=
  Rigid.unique (cyc D) hp (by simp [h.trace_conjugate_eq_trace_inv]) hi (eq_of_frob D ((h.cont_trace.localHom f).congr (by simp)) hc
    fun w φ k => by simp [Det.trace, hf w φ k, h.goodFrob k])

variable (Z : Slices Y)
include Z

end IsRho

end ArtinSoluble.R
