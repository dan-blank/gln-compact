import AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.InfinitesimalCharacters

open NumberField Filter RamanujanSelberg
noncomputable section
namespace GeneralLinearForms.Reciprocity.Curve
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local ArithmeticRepresentations₂ Exponents
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

variable (K ℓ) in
structure Leaves : Prop where
  module (E : WeierstrassCurve K) : St_module ℓ E
  powers (E : WeierstrassCurve K) : St_powers ℓ E
  simple (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ) (E : WeierstrassCurve K) : St_simple C j E
  field (E : WeierstrassCurve K) : St_field ℓ E
  strong (E : WeierstrassCurve K) : St_strong ℓ E

theorem Leaves.exists (h : Leaves K ℓ) (E : WeierstrassCurve K) [e : E.IsElliptic] : ∃ (r : LAdicRep K ℓ 2) (s : ∀ n, LAdicRep K ℓ (n + 1)), IsTateModule E r ∧ Powers E r s ∧
    ∀ n μ d, GaussianFoundations.EllipticCurves.HasType E μ d → HasPole (symSys E n) (if d ∣ n then 1 else 0) ∧ (Irreducible (s n) ↔ Simple d n) := by
  obtain ⟨r, m, tr⟩ := h.module E e
  obtain ⟨s, p⟩ := h.powers E e r tr
  obtain ⟨C⟩ := Chart.nonempty K
  obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv ℓ
  exact ⟨r, s, m, p, fun n => (h.simple C j E r s p n).2⟩

variable (L : ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime], Leaves K ℓ)
include L

theorem galois_of (R : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Restricts ℚ ℓ) : Galois := by
  intro K _ _ ℓ _
  refine ⟨fun n => ?_, fun E _ => ?_⟩
  · obtain ⟨e, two⟩ := GaussianFoundations.Fourth.first_example.curve
    obtain ⟨r, s, -, p, -⟩ := (L ℚ ℓ).exists _ (e := e)
    let ψ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K := (IsAlgClosure.equivOfAlgebraic ℚ K _ _).symm
    obtain ⟨t, x, i⟩ := (L ℚ ℓ).strong _ r s p ((GaussianFoundations.Fourth.elliptic_curves ℚ _).generic two) K ψ n
    exact ⟨t, i, (R ℓ K ψ _ _ t x).2 (p.arithmetic n)⟩
  · obtain ⟨r, s, m, p, h⟩ := (L K ℓ).exists E
    exact ⟨r, m, p.traces, p.one ▸ p.arithmetic 1, (L K ℓ).field E r s p, fun n => ⟨s n, p.isSym n, p.arithmetic n, p.pure n, fun μ d x => (h n μ d x).2⟩⟩

end GeneralLinearForms.Reciprocity.Curve
