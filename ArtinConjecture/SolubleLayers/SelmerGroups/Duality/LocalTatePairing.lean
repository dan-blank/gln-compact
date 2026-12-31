import ArtinConjecture.SolubleLayers.SelmerGroups.Models.LocalDuality

noncomputable section

open Function IsLocalRing Matrix

namespace ArtinSoluble.LocalPair

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {w : Place p} {H : Subgroup (𝔾 p)} {S : Set (Place p)} {A R ι : Type}
  [CommRing A] [CommRing R] [Algebra A R] [Fintype ι]

variable (A) in
def pair (h h' : LG K w → ι → R) : R := inv A fun a b => h a ⬝ᵥ (h' (a * b) - h' a)

variable [DecidableEq ι]

variable [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]

theorem eps_dot (hp : (p : A) ∈ nonunits A) (r : MatRep H ι R) (g : H) (x y : ι → R) :
    epsA A (g : 𝔾 p) • (x ⬝ᵥ y) = r.lin g x ⬝ᵥ (r.tate A).lin g y := by
  obtain ⟨ψ⟩ := padicHom_nonempty hp
  rw [MatRep.lin_apply, MatRep.lin_apply, MatRep.tate_apply, epsChar_eq hp ψ, smul_mulVec, dotProduct_smul, epsA_eq_map_eps hp ψ,
    dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec, algebraMap_smul]

theorem isTwo_cup (hp : (p : A) ∈ nonunits A) {r : MatRep H ι R} {J J' h h'} (hh : IsContCocycle A r.lin J h)
    (hh' : IsContCocycle A (r.tate A).lin J' h') : IsTwo A fun a b => h a ⬝ᵥ (h' (a * b) - h' a) := by
  refine ⟨hp, (hh.cont.comp continuous_fst).map₂ ((hh'.cont.comp continuous_mul).sub (hh'.cont.comp continuous_fst))
    (dotProductBilin A A), fun a b d => ?_⟩
  simp only [hh'.mul, add_sub_cancel_left]
  simp only [eps_dot hp r, hh.mul, map_mul, Module.End.mul_apply, map_add, add_dotProduct, dotProduct_add]
  ring

section Local

variable {r : MatRep (LG K w) ι R} {h h' : LG K w → ι → R}

theorem pair_map (hp : (p : A) ∈ nonunits A) (hh : IsContCocycle A r.lin ∅ h) (hh' : IsContCocycle A (r.tate A).lin ∅ h')
    {R' ι' : Type} [CommRing R'] [Algebra A R'] [Fintype ι'] (f : R →ₗ[A] R') {k k' : LG K w → ι' → R'}
    (e : ∀ a b, k a ⬝ᵥ k' b = f (h a ⬝ᵥ h' b)) : pair A k k' = f (pair A h h') := by
  rw [pair, pair, ← (isTwo_cup hp hh hh').inv_map]
  simp only [dotProduct_sub, e, map_sub]

variable (r) in
def bilin (hp : (p : A) ∈ nonunits A) : contCocycles A r.lin ∅ →ₗ[R] contCocycles A (r.tate A).lin ∅ →ₗ[R] R :=
  .mk₂ R (fun h h' => pair A h.1 h'.1)
    (fun h k h' => by
      simp only [pair, Submodule.coe_add, Pi.add_apply, add_dotProduct]
      exact (isTwo_cup hp (mem_contCocycles.1 h.2) (mem_contCocycles.1 h'.2)).inv_add
        (isTwo_cup hp (mem_contCocycles.1 k.2) (mem_contCocycles.1 h'.2)))
    (fun c h h' => pair_map hp (mem_contCocycles.1 h.2) (mem_contCocycles.1 h'.2) (LinearMap.mulLeft A c) (by simp))
    (fun h h' k' => by
      simp only [pair, Submodule.coe_add, Pi.add_apply, add_sub_add_comm, dotProduct_add]
      exact (isTwo_cup hp (mem_contCocycles.1 h.2) (mem_contCocycles.1 h'.2)).inv_add
        (isTwo_cup hp (mem_contCocycles.1 h.2) (mem_contCocycles.1 k'.2)))
    fun c h h' => pair_map hp (mem_contCocycles.1 h.2) (mem_contCocycles.1 h'.2) (LinearMap.mulLeft A c) (by simp)

@[simp] theorem bilin_apply (hp : (p : A) ∈ nonunits A) (h h') : bilin r hp h h' = pair A h.1 h'.1 := rfl

end Local

theorem exists_cobd_left {κ : Type} [Field κ] [Algebra A κ] {ρ : MatRep K.toSubgroup ι κ} (hρ : ρ.IsRep A S)
    {h : LG K w → ι → κ} (hh : IsContCocycle A (ρ.res inf_le_right).lin ∅ h)
    (h0 : ∀ h', IsContCocycle A ((ρ.res inf_le_right).tate A).lin ∅ h' → pair A h h' = 0) :
    ∃ x, cobd (ρ.res inf_le_right).lin x = h := by
  have hp := hρ.p_mem
  obtain ⟨E, _, _, _, r, f, hr, -, e, -⟩ := Model.exists_finite_alg hρ.cont.isCont
  obtain ⟨_, sm⟩ : ∃ _ : Module E (ι → κ), ∀ (c : E) (x : ι → κ), c • x = f c *ᵥ x :=
    letI := Matrix.Module.matrixModule (ι := ι) (R := κ) (M := κ)
    ⟨Module.compHom _ f.toRingHom, fun _ _ => rfl⟩
  have : IsScalarTower A E (ι → κ) := ⟨fun a c x => by rw [sm, sm, _root_.map_smul, smul_mulVec]⟩
  have : SMulCommClass κ E (ι → κ) := ⟨fun a c x => by rw [sm, sm, mulVec_smul]⟩
  have hc : IsContCocycle A (Model.act (ι → κ) (r.comp (incl w))) ∅ h :=
    ⟨fun a b => by simp [hh.mul, sm, e], hh.cont, by simp⟩
  obtain ⟨m, n, D, u, U⟩ := exists_isUniv hp (r := r.comp (incl w)) (hr.comp (continuous_subtype_val.subtype_mk _))
  refine (U.exists_cobd hp hr hc ?_).imp fun x hx => funext fun g => by simp [hx, sm, e]
  by_contra no
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (obs A D u h)
  obtain ⟨φ, h1, h2⟩ := Submodule.exists_le_ker_of_notMem (p := img (ι → κ) κ D) (v := x)
    fun a => no (hx.symm.trans ((Submodule.Quotient.mk_eq_zero _).2 a))
  let F := (img (ι → κ) A D).liftQ (φ.restrictScalars A) fun _ a => h2 a
  obtain ⟨c1, c2⟩ := (U (ι → κ)).1
  obtain ⟨h', c, d⟩ : ∃ h' : LG K w → ι → κ, IsCont A h' ∧ ∀ g x, x ⬝ᵥ h' g = F (co (ι → κ) A D u g x) :=
    ⟨fun g i => F (co (ι → κ) A D u g fun j => if i = j then 1 else 0), .pi fun i => (c1.map₂ (.const _) .id).map F, fun g x =>
      ((φ ∘ₗ LinearMap.pi fun j => u g j • (LinearMap.id : (ι → κ) →ₗ[κ] ι → κ)).pi_apply_eq_sum_univ x).symm⟩
  refine h1 ((congrArg F hx).trans ?_)
  rw [obs, ← (U.isTwo hp hc).inv_map, ← h0 h' ⟨fun a b => dotProduct_eq _ _ fun x => ?_, c, by simp⟩]
  · simp only [pair, dotProduct_sub, d, _root_.map_sub]
  have k := eps_dot hp (ρ.res inf_le_right) a ((ρ.res inf_le_right).lin a⁻¹ x) (h' b)
  rw [Representation.self_inv_apply, ← smul_dotProduct] at k
  simp only [dotProduct_comm _ x, dotProduct_add, ← k, d, ← _root_.map_add F]
  exact congrArg F ((c2 a b x).trans (by rw [sm, MonoidHom.comp_apply, e]; rfl))

end ArtinSoluble.LocalPair
