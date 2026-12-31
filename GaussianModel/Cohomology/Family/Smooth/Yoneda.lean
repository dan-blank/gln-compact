import GaussianModel.Cohomology.Family.Smooth.Defs
import GaussianModel.Cohomology.Classes.Sheaf.ExactSequences
import GaussianModel.Cohomology.Complexes.Abelian

set_option backward.isDefEq.respectTransparency false

namespace RamanujanBound.Variety.Rep
open CategoryTheory Function
variable {k : Type} [Field k] {X : Variety k} {Λ : Type} [Ring Λ] [Algebra k Λ] {B E F G M N Q Q' N' : X.Rep Λ}

instance projective_freeOn (V : Type) [AddCommGroup V] [Module k V] [Module Λ V] [IsScalarTower k Λ V] [Module.Projective Λ V] (g : X.G) :
    CategoryTheory.Projective (X.freeOn Λ V g) := by
  obtain ⟨g, rfl⟩ := neg_surjective g
  refine ⟨fun {E F} u p e => ?_⟩
  let i : V →ₗ[Λ] (X.freeOn Λ V (-g)).Part g := ⟨⟨fun v => ⟨(1 : X.A) ⊗ₜ v, Mod.tmul_mem_times (M := X.O) (by simpa using X.one_mem) v⟩,
    fun _ _ => Part.ext (TensorProduct.tmul_add ..)⟩, fun _ _ => rfl⟩
  obtain ⟨f, h⟩ := Module.projective_lifting_property (p.part g) (u.part g ∘ₗ i) (part_surjective ((GaussianCohomology.Cut.epi_rep _).1 e) g)
  refine ⟨E.fromFree f, hom_ext fun x => x.inductionOn (fun (a : X.A) v => ?_) fun _ _ a b => by simp only [map_add, a, b]⟩
  exact ((p.hom.map_smul a (f v).1).trans congr(a • ($h v).1)).trans ((u.hom.map_smul ..).symm.trans (congrArg _ (TensorProduct.tmul_eq_smul_one_tmul a v).symm))

theorem sheafExact_iff {u : E ⟶ F} {v : F ⟶ G} : SheafExact u v ↔ (∀ m, v (u m) = 0) ∧ ∀ (x : X.Point) n, v n = 0 → ∃ a ∉ x.ideal, ∃ m, u m = a • n :=
  ⟨fun h => ⟨h.zero, fun x => (exactOn_iff h.zero).1 h.exact x trivial⟩, fun h => ⟨h.1, (exactOn_iff h.1).2 fun x _ => h.2 x⟩⟩

theorem SheafExact.exists {u : E ⟶ F} {v : F ⟶ G} (h : SheafExact u v) (x : X.Point) {n} (z : v n = 0) : ∃ a ∉ x.ideal, ∃ m, u m = a • n :=
  (sheafExact_iff.1 h).2 x n z

end RamanujanBound.Variety.Rep
