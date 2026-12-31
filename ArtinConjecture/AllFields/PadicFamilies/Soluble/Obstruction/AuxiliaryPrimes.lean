import ArtinConjecture.AllFields.GaloisPoints.FramedLifting.LocallyConstantCochains
import ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.SL.SolubleObstruction
open ArtinSoluble ArtinSoluble.CA Gal Framed IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : ArtinAllFields.Fld E} {n : ℕ} {α β ι R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
open Filter

theorem finite_pow [IsCNL R] [h : Finite (ResidueField R)] (a : ℕ) : Finite (R ⧸ maximalIdeal R ^ a) :=
  have : Finite (R ⧸ maximalIdeal R) := h
  Ideal.finite_quotient_pow (IsNoetherian.noetherian _) a

theorem exists_ultrafilter_limit₂ [IsCNL R] [Finite (ResidueField R)] (U : Ultrafilter α) (s : α → R) : ∃ b, ∀ a : ℕ, ∀ᶠ i in U, s i - b ∈ maximalIdeal R ^ a := by
  have (a : ℕ) : ∃ b, ∀ᶠ i in U, s i - b ∈ maximalIdeal R ^ a := by
    have := finite_pow (R := R) a
    obtain ⟨⟨b⟩, h⟩ := (U.eventually_exists_iff (P := fun b i => Ideal.Quotient.mk (maximalIdeal R ^ a) (s i) = b)).1 (.of_forall fun _ => ⟨_, rfl⟩)
    exact ⟨b, h.mono fun _ => Ideal.Quotient.eq.1⟩
  choose b h using this
  obtain ⟨L, e⟩ := IsPrecomplete.prec' (I := maximalIdeal R) b fun {a c} le => by
    obtain ⟨i, x, y⟩ := ((h a).and (h c)).exists
    simpa [SModEq.sub_mem] using sub_mem (Ideal.pow_le_pow_right le y) x
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at e
  exact ⟨L, fun a => (h a).mono fun i m => by simpa using add_mem m (e a)⟩

variable (S : F.Lev)
variable [Fintype ι] [DecidableEq ι]

end ArtinAllFields.SL.SolubleObstruction
