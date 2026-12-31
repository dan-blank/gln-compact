import ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.TrivialBaseChange
set_option autoImplicit false
open Filter Topology
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.e_s3
open LocalCorrespondence LocalCorrespondence.LF

section weil
variable {x y : LocalCorrespondence.LF}

def galoisConjugation (e : Ext x y) (hs : Function.Surjective e.f) (σ : Gal(x.Kb/x.K)) : Gal(y.Kb/y.K) :=
  AlgEquiv.ofRingEquiv (f := e.b.symm.trans (σ.toRingEquiv.trans e.b)) (fun a => by
    obtain ⟨z, rfl⟩ := hs a
    simp only [RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, RingEquiv.coe_toEquiv]
    rw [← e.comm z, RingEquiv.symm_apply_apply]
    simp)

theorem galoisConjugation_apply (e : Ext x y) (hs : Function.Surjective e.f) (σ : Gal(x.Kb/x.K)) (z : y.Kb) :
    galoisConjugation e hs σ z = e.b (σ (e.b.symm z)) := rfl

def weilAmbientConjugation (e : Ext x y) (hs : Function.Surjective e.f) :
    (Gal(x.Kb/x.K) × Multiplicative ℤ) →* (Gal(y.Kb/y.K) × Multiplicative ℤ) where
  toFun p := (galoisConjugation e hs p.1, p.2)
  map_one' := by
    ext z
    · simp [galoisConjugation_apply]
    · rfl
  map_mul' p q := by
    ext z
    · simp [galoisConjugation_apply]
    · rfl

theorem weilAmbientConjugation_mem (e : Ext x y) (hs : Function.Surjective e.f) (hq : y.q = x.q) (u : x.W) :
    weilAmbientConjugation e hs u.1 ∈ y.W := by
  have : x.W ≤ (y.W).comap (weilAmbientConjugation e hs) := by
    rw [LocalCorrespondence.LF.W, Subgroup.closure_le]
    intro s hs'
    apply Subgroup.subset_closure
    refine ⟨hs'.1, fun ζ m hm hζ => ?_⟩
    show galoisConjugation e hs s.1 ζ = ζ ^ y.q
    rw [galoisConjugation_apply]
    have h1 : (e.b.symm ζ) ^ x.q ^ m = e.b.symm ζ := by rw [← map_pow, ← hq, hζ]
    rw [hs'.2 _ m hm h1, map_pow, RingEquiv.apply_symm_apply, hq]
  exact this u.2

theorem lift_inertia (e : Ext x y) (hd : e.deg = 1) (hq : y.q = x.q) (u : x.W) (hu : deg u = 0) :
    ∃ u' : y.W, deg u' = 0 ∧ e.Im u' u := by
  have hs : Function.Surjective e.f := fun a => by
    obtain ⟨z, hz, -⟩ := deg_one e hd a; exact ⟨z, hz⟩
  refine ⟨⟨weilAmbientConjugation e hs u.1, weilAmbientConjugation_mem e hs hq u⟩, hu, fun z => ?_⟩
  show e.b (u.1.1 z) = galoisConjugation e hs u.1.1 (e.b z)
  rw [galoisConjugation_apply, RingEquiv.symm_apply_apply]

end weil
end ArtinGaloisProofs.e_s3
