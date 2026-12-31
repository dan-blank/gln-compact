import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Steps

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {S : Finset (Pl k)}

theorem Disc.countable {G Λ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LocallyCompactBorelGroup G] [Group Λ] {j : Λ →* G} (h : Disc j) : Countable Λ := by
  rw [← Set.countable_univ_iff, ← Set.preimage_univ (f := j), ← iUnion_compactCovering G, Set.preimage_iUnion]
  exact Set.countable_iUnion fun i => (h _ (isCompact_compactCovering G i)).countable

theorem Like.comp {G G' H L : Type} [Group G] [Group G'] [Group H] [Group L] {ι : H →* G} {ν : G →* G'} {φ w} (h : Like ι φ (ν.comp ι) w) (f : L →* H) :
    Like (ι.comp f) φ (ι.comp f) (w ∘ ν) := fun B hB g => by
  have := h (B.mapDomain f) (fun g => by rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_mul ..]; exact hB g) (ν g)
  rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_mul ..] at this
  simpa using this

theorem scalarUnit_val_eq_smul_one {A : Type} [CommRing A] (z : Aˣ) : (blockScalarDiagonal n z : GL (Fin n) A).val = z.val • 1 := by
  ext a b; simp [blockScalarDiagonal, diagonal_apply, one_apply]
theorem map_scalarMatrix {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : Aˣ) :
    GeneralLinearGroup.map f (blockScalarDiagonal n z : GL (Fin n) A) = blockScalarDiagonal n (Units.map f.toMonoidHom z) := by
  ext a b; simp [scalarUnit_val_eq_smul_one, one_apply, apply_ite f]

theorem exists_localEmbedding_scalarMatrix_eq (v : Pl k) (z : (v.adicCompletion k)ˣ) : ∃ y, (finitePlaceEmbedding v (blockScalarDiagonal n z) : G k n) = blockScalarDiagonal n y := by
  have C := Main.Top.adelicAnalysis_aux_three_holds k 1
  have e : ∀ {B : Type} [CommRing B] (f : Ad k →+* B), GeneralLinearGroup.map f (blockScalarDiagonal n (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 z) : G k 1)) : G k n) =
      blockScalarDiagonal n (GeneralLinearGroup.det (GeneralLinearGroup.map f (finitePlaceEmbedding v (blockScalarDiagonal 1 z) : G k 1))) := fun f => by
    rw [map_scalarMatrix]; congr 1; exact Units.ext (f.map_det _)
  have o : ∀ {B : Type} [CommRing B], (blockScalarDiagonal n 1 : GL (Fin n) B) = 1 := Units.ext (by simp [scalarUnit_val_eq_smul_one])
  have J := (Main.Top.adelicAnalysis_aux_three_holds k n).jF v (blockScalarDiagonal n z)
  refine ⟨GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 z) : G k 1), (Main.Top.adelicAnalysis_aux_three_holds k n).ext _ _ ?_ fun w => ?_⟩
  · rw [J.1, glInfiniteComponent, e, ← glInfiniteComponent, (C.jF v _).1, map_one, o]
  · rw [gv, e, ← gv, ← gv]
    by_cases hw : w = v
    · subst hw; rw [J.2.1, (C.jF w _).2.1]; congr 1; exact Units.ext (by simp [scalarUnit_val_eq_smul_one])
    · rw [J.2.2 w hw, (C.jF v _).2.2 w hw, map_one, o]

end GeneralLinearForms.JacquetLanglandsSteinberg
