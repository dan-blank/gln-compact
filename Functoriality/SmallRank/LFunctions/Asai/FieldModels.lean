import Functoriality.SmallRank.LFunctions.Asai.SymmetricSquareMultisets
import Functoriality.SmallRank.AutomorphicForms.FieldTransport.Clauses
import Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Functoriality.SmallRank.AutomorphicForms.Temperedness.XiExponent
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Temperedness
import Functoriality.SmallRank.AutomorphicForms.SatakeForm.Clauses
import Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedParameters
import Functoriality.SmallRank.PadicGroups.JacquetExponents.Bound
import Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Functoriality.SmallRank.LFunctions.ExteriorSquare.Statement
import Functoriality.SmallRank.LFunctions.Asai.GlobalIdentity
import Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
import Functoriality.SmallRank.LFunctions.ExteriorSquare.LittlewoodIdentity
import Functoriality.SmallRank.LFunctions.Asai.FamilyIntegral
import Functoriality.SmallRank.LFunctions.ExteriorSquare.LittlewoodCombinatorics
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open CharactersWithLocalConditions (Fld)
open ArtinSatoTate (sa saI)
namespace FieldModels
open RamanujanSelberg.ClauseTransportFieldIso (Rel)
theorem setup {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K) :
    ∃ a : RamanujanSelberg.Pl K ≃ RamanujanSelberg.Pl k, (∀ v x, x ∈ (a v).asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* K) x ∈ v.asIdeal) ∧
      (∀ v, RamanujanSelberg.q (a v) = RamanujanSelberg.q v) ∧ (∀ y : UC K, ∃ x, Rel σ a x y) ∧ ∀ x : UC k, ∃ y, Rel σ a x y := by
  obtain ⟨pl, h1, h2⟩ := RamanujanSelberg.tr k K σ
  obtain ⟨pl', h1', h2'⟩ := RamanujanSelberg.tr K k σ.symm
  have inv : ∀ v, pl' (pl v) = v := fun v => by
    apply HeightOneSpectrum.ext
    ext x
    rw [h1', h1]
    have : RingOfIntegers.mapRingHom (σ : k →+* K) (RingOfIntegers.mapRingHom (σ.symm : K →+* k) x) = x :=
      RingOfIntegers.ext (σ.apply_symm_apply _)
    rw [this]
  refine ⟨pl, h1, fun v => RamanujanSelberg.ClauseTransportFieldIso.q_eq σ v _ (h1 v), fun y => ?_, fun x => ?_⟩
  · obtain ⟨x, e1, e2, e3⟩ := h2 y
    exact ⟨x, e1, e2, fun v => (e3 v).1, fun v => (e3 v).2.1, fun v => (e3 v).2.2.1, fun v => (e3 v).2.2.2⟩
  · obtain ⟨y, e1, e2, e3⟩ := h2' x
    refine ⟨y, e1.symm, fun τ => ?_, fun v => ?_, fun v hs => ?_, fun v => ?_, fun v => ?_⟩
    · have := e2 (τ.comp (σ : k →+* K))
      have c : (τ.comp (σ : k →+* K)).comp (σ.symm : K →+* k) = τ := by ext z; simp
      rw [c] at this
      exact this.symm
    · have := (e3 (pl v)).1
      rw [inv] at this
      exact this.symm
    · have h := (e3 (pl v))
      rw [inv] at h
      exact (h.2.1 (h.1.1 hs)).symm
    · have h := (e3 (pl v)).2.2.1
      rw [inv] at h
      exact h.symm
    · have h := (e3 (pl v)).2.2.2
      rw [inv] at h
      exact h.symm
end FieldModels
end CyclicBaseChange.A
end
end
