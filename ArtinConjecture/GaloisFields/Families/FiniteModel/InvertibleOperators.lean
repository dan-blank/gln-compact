import ArtinConjecture.GaloisFields.Statements.FiniteModel.IntegralModel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelConjugation
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section conj
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem pow_conj (e : V ≃ₗ[K] W) (T : Module.End K V) (S : Module.End K W) (h : ∀ z, e (T z) = S (e z))
    (a : K) (k : ℕ) (z : V) : e (((T - a • 1) ^ k) z) = ((S - a • 1) ^ k) (e z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    congr 1
    simp [h]

theorem maxGen_map (e : V ≃ₗ[K] W) (T : Module.End K V) (S : Module.End K W) (h : ∀ z, e (T z) = S (e z)) (a : K) :
    (T.maxGenEigenspace a).map e.toLinearMap = S.maxGenEigenspace a := by
  ext y
  simp only [Submodule.mem_map, Module.End.mem_maxGenEigenspace]
  constructor
  · rintro ⟨x, ⟨k, hk⟩, rfl⟩
    exact ⟨k, by rw [LinearEquiv.coe_coe, ← pow_conj e T S h, hk, map_zero]⟩
  · rintro ⟨k, hk⟩
    refine ⟨e.symm y, ⟨k, ?_⟩, by simp⟩
    apply e.injective
    rw [pow_conj e T S h, LinearEquiv.apply_symm_apply, hk, map_zero]

theorem unitPart_map {B : Base} [Module (Ql B.p) V] [Module (Ql B.p) W] (e : V ≃ₗ[Ql B.p] W) (T : Module.End (Ql B.p) V)
    (S : Module.End (Ql B.p) W) (h : ∀ z, e (T z) = S (e z)) :
    (unitPart (B := B) T).map e.toLinearMap = unitPart (B := B) S := by
  unfold unitPart
  rw [Submodule.map_iSup]
  exact iSup_congr fun a => maxGen_map e T S h a.1

theorem nilPart_map {B : Base} [Module (Ql B.p) V] [Module (Ql B.p) W] (e : V ≃ₗ[Ql B.p] W) (T : Module.End (Ql B.p) V)
    (S : Module.End (Ql B.p) W) (h : ∀ z, e (T z) = S (e z)) :
    (nilPart (B := B) T).map e.toLinearMap = nilPart (B := B) S := by
  unfold nilPart
  rw [Submodule.map_iSup]
  exact iSup_congr fun a => maxGen_map e T S h a.1

theorem map_iInf_equiv {ι : Type} (e : V ≃ₗ[K] W) (P : ι → Submodule K V) :
    (⨅ j, P j).map e.toLinearMap = ⨅ j, (P j).map e.toLinearMap := by
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.comap_iInf]
  exact iInf_congr fun j => (Submodule.map_equiv_eq_comap_symm e (P j)).symm

theorem map_inf_equiv (e : V ≃ₗ[K] W) (P Q : Submodule K V) :
    (P ⊓ Q).map e.toLinearMap = P.map e.toLinearMap ⊓ Q.map e.toLinearMap :=
  Submodule.map_inf _ e.injective

end conj

end ArtinGaloisProofs.FiniteModelConjugation
