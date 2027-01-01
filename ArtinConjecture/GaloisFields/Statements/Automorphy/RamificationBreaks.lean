import ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
import ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
set_option autoImplicit false
open scoped NumberField Matrix Classical Polynomial
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.Loc
open ArtinGalois.BEnd (StepAt SameBreaks)
noncomputable section
namespace ArtinGalois.BMid
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def castRepDimension {m : ℕ} (h : m = n) (r : Rep p n) : Rep p m := h ▸ r
section base
variable {d1 : I1} {d2 : I2 d1} (d3 : I3 p d1 d2) [IsCMField d2.k]
structure Base (κ : ℕ) (Sf : Finset (RamanujanSelberg.Pl d2.k)) (f : RamanujanSelberg.Form d2.k) (r : Rep p f.n) : Prop where
  ne : Sf.Nonempty
  conj : ∀ w ∈ Sf, ∀ w', UnitaryTraceFormula.IsConjugatePlace w w' → w' ∈ Sf
  off : ∀ w ∈ Sf, (p : 𝓞 d2.k) ∉ w.asIdeal
  split : ∀ w ∈ Sf, ∀ P : Ideal Zb, P.IsMaximal → w.asIdeal = P.under (𝓞 d2.k) → DecompositionGroupAt P ⊓ Gal d2.kp ≤ Gal d2.k'
  pol : ArtinGalois.Aut.Polarised f
  rank : f.n = p
  step : ArtinGalois.Aut.Step (κ : ℤ) f
  bel : ArtinGalois.Aut.Belongs d3.ι f r
  red : RedIs d2.k r d3.residualCharpoly
  sc : ∀ w ∈ Sf, ArtinGalois.Aut.IsSupercuspidalAt w f.φ
  unr : ∀ w ∉ Sf, ArtinGalois.Aut.Unr w f.φ
  baseBreakIffEqOne : ∀ j : Qb →+* Ql p, Ind j d3.v0 → ∀ i, Break (localGaloisSubgroup j d2.k d3.v0) (pullbackToLocalGalois j r) κ i ↔ i = 1
end base
def BreakUnit : Prop := ∀ (p b κ i f : ℕ) [Fact p.Prime] (H : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p (2 * b + 1)) r (γ : Γ p), 0 < κ →
  IsCrystallineRep H U → (∀ τ, HasHodgeTateWeightMultiset H U τ (stepWeights b κ)) → PadicHodge.IsWeilDeligneRepOf H U r 0 → γ ∈ H → 0 < f → PadicHodge.Deg γ 0 f → 0 < i → i < 2 * b + 1 →
  let c : PadicAlgClosure p := (p : PadicAlgClosure p) ^ (f * (κ * i * (2 * b + 1 - i) / 2)) * (((r γ).charpoly.roots).map (·⁻¹)).esymm i
  ‖c‖ ≤ 1 ∧ (‖c‖ = 1 ↔ Break H U κ i)
def CountAlg : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : LocalLiftingRing.Cf p) (Δ : Type) [Group Δ] [Finite Δ] (H : Subgroup Δ)
  (θ : H →* (LocalLiftingRing.OE E)ˣ) (d : ℕ) (e : (Fin d → MonoidAlgebra (LocalLiftingRing.OE E) Δ) →ₗ[MonoidAlgebra (LocalLiftingRing.OE E) Δ]
    (Fin d → MonoidAlgebra (LocalLiftingRing.OE E) Δ)), FiniteDimensional ℚ_[p] E → IsPGroup p Δ → e ∘ₗ e = e →
  Module.finrank (LocalLiftingRing.OE E) (Submodule.span (LocalLiftingRing.OE E)
      {x | e x = x ∧ ∀ h : H, MonoidAlgebra.of (LocalLiftingRing.OE E) Δ h • x = (θ h : LocalLiftingRing.OE E) • x}) =
    H.index * Module.finrank (LocalLiftingRing.OE E) (Submodule.span (LocalLiftingRing.OE E)
      {x | e x = x ∧ ∀ g : Δ, MonoidAlgebra.of (LocalLiftingRing.OE E) Δ g • x = x})

end ArtinGalois.BMid
