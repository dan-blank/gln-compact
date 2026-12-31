import GaussianModel.Cohomology.GenericFibre.RationalFunctionField.CountingPolynomials

noncomputable section
namespace GaussianCohomology
open GaussianFoundations.Laurent Set Function TensorProduct Extend

variable {k K R R' E : Type} [Field k] [Field K] [Algebra k K] [OpField R] [OpField R'] [OpField E] [Algebra k R] [Algebra k R'] [Algebra K R']
  [IsScalarTower k K R'] {i : R →ₒ[k] R'}

variable (k K) in
theorem Extend.exists_copy (g : GaussianFoundations.Laurent.Sym) (p : R ⊗[k] K) : ∃ q, ∀ (E : Type) [OpField E] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    (j : R →ₒ[k] E), g • ev K j p = ev K j q := by
  induction p using TensorProduct.inductionOn with
  | tmul r v => exact ⟨(g • r) ⊗ₜ v, by simp [Algebra.smul_def, RamanujanBound.smul_algebraMap]⟩
  | add x y a b => obtain ⟨p, a⟩ := a; obtain ⟨q, b⟩ := b; exact ⟨p + q, fun _ _ _ _ _ _ => by simp [a, b]⟩

namespace IsRational
variable (h : IsRational K i)
include h

theorem generates_ev : Generates (ev K i) := fun φ N m =>
  h.generates φ N (Sum.forall.2 ⟨fun x => by simpa using m (x ⊗ₜ 1), fun c => by simpa [Algebra.smul_def] using m (1 ⊗ₜ c)⟩)

theorem exists_emb [Algebra k E] [Algebra K E] [IsScalarTower k K E] (j : R →ₒ[k] E) (n : Indep k j.toOpHom (range (algebraMap K E))) :
    ∃ φ : R' →ₒ[K] E, ∀ x, φ (i x) = j x := by
  obtain ⟨φ, e⟩ := Generates.extend (a := (ev K i).toRingHom) h.generates_ev (ev K j).toRingHom Algebra.TensorProduct.includeLeftRingHom i.toOpHom j.toOpHom
    (by simp) (fun p => (rank_ev_le n h.indep p).antisymm (rank_ev_le h.indep n p)) fun g p => (exists_copy k K g p).imp fun _ e => ⟨e _ i, e _ j⟩
  exact ⟨⟨φ, fun c => by simpa [Algebra.smul_def] using e (1 ⊗ₜ c)⟩, fun x => show φ _ = _ by simpa using e (x ⊗ₜ 1)⟩

theorem exists_hom (j : R →ₒ E) (f : K →+* Scalar E) (e : ∀ c, algebraMap _ E (f (algebraMap k K c)) = j (algebraMap k R c))
    (n : Indep k j (range fun c => algebraMap _ E (f c))) : ∃ φ : R' →ₒ E, (∀ x, φ (i x) = j x) ∧ ∀ c, φ (algebraMap K R' c) = algebraMap _ E (f c) :=
  let _ := algebraAlong k j
  let _ := algebraOfScalar f
  have : IsScalarTower k K E := .of_algebraMap_eq fun c => (e c).symm
  let ⟨φ, q⟩ := h.exists_emb ⟨j, fun _ => rfl⟩ n
  ⟨φ.toOpHom, q, φ.commutes'⟩

end IsRational

end GaussianCohomology
