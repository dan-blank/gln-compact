import Functoriality.SmallRank.PadicGroups.SquareIntegrable.Segments
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.SquareIntegrableExponents.SegmentParametrization
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open SymplecticTransfer hiding IndS dualP
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Jac
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
variable {x : Pt} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {a : BoundedIrreducibleWeilCharacter x.k x.P} {j : ℕ} {t : ℝ} {r : RecFun x}
structure SegmentRecProperties (x : Pt) (r : RecFun x) : Prop where
  pos : ∀ a, 0 < (locOf x).dim a
  iso : ∀ ι [Fintype ι] [DecidableEq ι] ι' [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) ρ ρ',
    Rp.Good ρ → IsIsomorphicRep (reidx e ρ) ρ' → r ι ρ = r ι' ρ'
  inj : ∀ ι [Fintype ι] [DecidableEq ι] ρ ρ', ∀ {a}, r ι ρ = {a} → r ι ρ' = {a} → IsIsomorphicRep ρ ρ'
  dim : ∀ ι [Fintype ι] [DecidableEq ι] ρ {a}, r ι ρ = {a} → parameterDim (r ι ρ) = Fintype.card ι
  surj : ∀ ι [Fintype ι] [DecidableEq ι] (a : IrrF x × ℝ), parameterDim (l := locOf x) {a} = Fintype.card ι → ∃ ρ, Rp.Good ρ ∧ r ι ρ = {a}
  tw : ∀ {ι} [Fintype ι] [DecidableEq ι] {ρ}, Rp.Good ρ → ∀ z, r ι (ρ.tw z) = twP z (r ι ρ)
  expo : ∀ {n} {σ : Rp (GLv (Fin n) x.v)}, σ.Good → ∀ {a t}, r _ σ = {((a, 0), t)} → HasCentralExponent₄ σ t
  sc : ∀ ι [Fintype ι] [DecidableEq ι] [LinearOrder ι] ρ, Nonempty ι → Rp.Good ρ →
    (SCusp ρ ↔ ∃ a t, r ι ρ = {((a, 0), t)})
  seg : ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) a (t : ℝ) ρ, 0 < n →
    (∀ i, (π i).Good ∧ r _ (π i) = {((a, 0), t)}) → Rp.Good ρ →
    Quo (ParabolicInducedSpace β π fun i => -rhoB β.r i) ρ → r _ ρ = {((a, β.r - 1), t)}
  red : ∀ {n} {a} {γ : Blocks n} {τ : ∀ i, Rp (GLv (γ.B i) x.v)} {T : ℝ},
    (∀ k, (τ k).Good ∧ r _ (τ k) = {((a, 0), T - k)}) → γ.r = 2 → ¬ IrrFn (ParabolicInducedSpace γ τ 0)
  fwd : ∀ {n}, 0 < n → ∀ δ : SqInt x.v (Fin n), ∃ b, r _ (AutomorphicComparison.squareIntegrableRep δ) = {(b, 0)}
variable (P : SegmentRecProperties x r)
include P
end LocalHarmonicAnalysis.SquareIntegrableExponents.SegmentParametrization
