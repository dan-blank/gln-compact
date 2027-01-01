import ArtinConjecture.SolubleLayers.Main.Layers.Defs
import Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
open NumberField IntermediateField
namespace ArtinSoluble.Main.Wide.LayerGaloisTheory
open CharactersWithLocalConditions (Fld Qb G Gal GalOver SolStep)
open SolubleTowers.InductionAlongTowers (dS derivedSeries_subgroup_map dS_eq_map_derivedSeries antitone_derivedSeriesOf)

section
variable {Γ S : Type} [Group Γ] [Group S] {A B : Subgroup Γ}
theorem dS_mono_of_le (h : A ≤ B) : ∀ n, dS A n ≤ dS B n
  | 0 => h
  | n + 1 => Subgroup.commutator_mono (dS_mono_of_le h n) (dS_mono_of_le h n)
theorem derivedSeries_add (m) : ∀ n, dS A (m + n) = dS (dS A m) n
  | 0 => rfl
  | n + 1 => by rw [← add_assoc, dS, derivedSeries_add m n, dS]

end

variable {F N : Type} [Field F] [NumberField F] [Field N] [NumberField N]
noncomputable def im (i : F →+* Qb) : Fld := i.toRatAlgHom.fieldRange
noncomputable def toIm (i : F →+* Qb) : F ≃+* im i := (AlgEquiv.ofInjectiveField i.toRatAlgHom).toRingEquiv
instance (i : F →+* Qb) : NumberField (im i) := .of_ringEquiv _ _ (toIm i)
theorem gal_anti {k l : Fld} (h : k ≤ l) : Gal l ≤ Gal k := IntermediateField.fixingSubgroup_antitone h
variable (N) in
theorem exists_ext [Algebra F N] (i : F →+* Qb) : ∃ j : N →+* Qb, j.comp (algebraMap F N) = i :=
  let _ := i.toAlgebra
  ⟨(IsAlgClosed.lift : N →ₐ[F] Qb), AlgHom.comp_algebraMap _⟩

def Grp (k : Fld) : Prop := ∃ (F₀ : Fld) (_ : NumberField F₀), IsTotallyReal F₀ ∧ F₀ ≤ k ∧
  ∃ M m, dS (Gal k) m ≤ M ∧ M ≤ Gal k ∧ ∀ g ∈ Gal F₀, M.map (MulAut.conj g).toMonoidHom ≤ M

theorem Grp.step {k l : Fld} {n} (h : Grp k) (le : k ≤ l) (s : dS (Gal k) n ≤ Gal l) : Grp l := by
  obtain ⟨F₀, nf, tr, l₀, M, m, a, b, c⟩ := h
  exact ⟨F₀, nf, tr, l₀.trans le, dS M n, m + n, (dS_mono_of_le (gal_anti le) _).trans ((derivedSeries_add m n).trans_le (dS_mono_of_le a n)), (dS_mono_of_le b n).trans s,
    fun g hg => (derivedSeries_subgroup_map _ _ _).trans_le (dS_mono_of_le (c g hg) n)⟩

end ArtinSoluble.Main.Wide.LayerGaloisTheory
