import ArtinConjecture.AllFieldsProofs.Statements.MainTheorem.Defs
import ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
import ArtinConjecture.AllFields.Assembly.Induction.FlagsLatticesDefs
import ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.EmbeddingsAbovePlace
import Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLattices
noncomputable section
open CategoryTheory NumberField Filter Topology ArtinAllFieldsProofs.Top
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
open DworkFamily.St (Ql)
variable {p : ℕ} [Fact p.Prime] {K : DworkFamily.St.Fld} [NumberField K] {O : Type} [CommRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]

open ArtinGaloisProofs.EigenvalueIntegrality in
theorem exists_ext (τ : K →+* Ql p) : ∃ e : Σ w : Pl K, Fv K w →+* Ql p, (p : 𝓞 K) ∈ e.1.asIdeal ∧ Continuous e.2 ∧ e.2.comp (algebraMap K _) = τ := by
  obtain ⟨σ, h⟩ := emb_ext (w := ⟨EmbeddingPrime₂ τ, embeddingPrime_isPrime τ, (Submodule.ne_bot_iff _).2 ⟨_, natCast_mem_embeddingPrime τ, Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero⟩⟩) τ fun _ => mem_embeddingPrime
  exact ⟨⟨_, σ⟩, natCast_mem_embeddingPrime τ, h⟩

theorem finite_mod : Finite (O ⧸ Ideal.span {(p : O)}) := by
  have : Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) := by rw [← PadicInt.maximalIdeal_eq_span_p]; exact .of_equiv _ PadicInt.residueField.symm.toEquiv
  simpa [Ideal.map_span] using (Module.finite_of_finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) : Finite (O ⧸ (Ideal.span {(p : ℤ_[p])}).map (algebraMap _ O)))

end ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
