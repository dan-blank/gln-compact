import ArtinConjecture.GaloisFields.Families.DihedralFamily.NonabelianDescent
import ArtinConjecture.GaloisFields.Families.DihedralFamily.TrivialEvaluation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HeckePolysInterpolate
open ArtinGalois.Fam ArtinGalois.Fam.HeckePolysInterpolate
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

theorem reach_le {K K' : Fld} (h : Reach K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => obtain ⟨e, he⟩ := h; exact ih.trans he.1

theorem off_of_prime_notMem {B : Base} (D : Datum B) (hS0 : D.S0p) (K1 : Fld) [NumberField K1] (h : D.kF ≤ K1)
    (w : RamanujanSelberg.Pl K1) (hw : (B.p : 𝓞 K1) ∉ w.asIdeal) : Off (D.noR K1 h) (fun _ => w) := by
  refine Filter.Eventually.of_forall fun n => ?_
  rw [limitPrimes_noR_eq_empty, Set.union_empty]
  rintro ⟨v, hv, P, -, hPK, hPF⟩
  apply hw
  have hv' : (B.p : 𝓞 D.F) ∈ v.asIdeal := (hS0 v).1 hv
  rw [← hPF] at hv'
  rw [← hPK]
  simp only [Ideal.under, Ideal.mem_comap, map_natCast] at hv' ⊢
  exact hv'

theorem powRoots_map {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') {N e : ℕ} {P Q : R[X]}
    (h : PowRoots N e P Q) : PowRoots N e (P.map g) (Q.map g) := fun L _ _ y => by
  obtain ⟨α, h1, h2⟩ := h L (y.comp g)
  exact ⟨α, by rw [Polynomial.map_map]; exact h1, by rw [Polynomial.map_map]; exact h2⟩

end ArtinGaloisProofs.HeckePolysInterpolate
