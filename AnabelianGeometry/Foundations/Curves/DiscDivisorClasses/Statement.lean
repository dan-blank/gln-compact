import Mathlib
import AnabelianGeometry.Foundations.RigidGeometry.TwoVariableSeries.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section PTdE
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r' : ℕ} {R Ω κ F' : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F'] [Algebra Ω F'] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {S' : Sv P r'} {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)
def IsDiscPlace (Q : HPlace Ω F') : Prop := ∃ j z, ‖b.j z‖ < 1 ∧ Q = X'.Q j z
end PTdE
def DiscPartDegreeAndClass : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C),
  ∀ (g : F') (E : HDiv Ω F'), IsPrincipalDivisorOf g E → U1 (X'.ex g) → HDiv.deg (E.filter (IsDiscPlace X')) = 0 ∧
    ∃ h, X'.io ⟨QuotientAddGroup.mk (E.filter (IsDiscPlace X')), h⟩ = S'.C.toCe.cl (X'.ex g)
def DiscDivisorUnique : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C),
  ∀ (d : ℕ) (t : Fin (d + 1) → S'.K) (u : S'.K) (Δ Δ₁ : HDiv Ω F'), LineDatumHasDivisor X' t u Δ → LineDatumHasDivisor X' t u Δ₁ → Δ = Δ₁
def DiscDivisorComparison₂ : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C),
  ∀ (d : ℕ) (k' : FinitePadicSubfield l) (t t' : Fin (d + 1) → S'.K) u u' ν (e : S'.K) Δ, IsLineDatum S'.C k'.1 ρ t u ν → IsLineDatum S'.C k'.1 ρ t' u' ν →
  U1 e → (∀ j m, S'.C.co e j m ∈ k'.1) → (∀ s, (∀ i, s * t' i ∈ S'.C.A) ↔ ∀ i, s * e * t i ∈ S'.C.A) → LineDatumHasDivisor X' t u Δ →
  ∃ (g : F') (E Γ : HDiv Ω F'), IsPrincipalDivisorOf g E ∧ U1 (X'.ex g) ∧ S'.C.toCe.cl (X'.ex g) - S'.C.toCe.cl e ∈ S'.C.toCe.G ρ ∧ HDiv.deg Γ = 0 ∧
    (∃ h, X'.io ⟨QuotientAddGroup.mk Γ, h⟩ ∈ S'.C.toCe.G ρ) ∧ LineDatumHasDivisor X' t' u' (Δ + E.filter (fun Q => ¬ IsDiscPlace X' Q) + Γ)
theorem deg_add_divisor {K F : Type} [Field K] [Field F] [Algebra K F] (D D' : HDiv K F) : HDiv.deg (D + D') = HDiv.deg D + HDiv.deg D' := by
  unfold HDiv.deg
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
end PadicSections.G.LocalCurveModels.Q
