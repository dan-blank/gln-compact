import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Measures

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E B' P E' P' E'' : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F] [Pf F]
  [Group E] [TopologicalSpace E] [Pf E] [Group B'] [TopologicalSpace B'] [Pf B'] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E']
  [Group P'] [TopologicalSpace P'] [Pf P'] [Group E''] [TopologicalSpace E''] [Pf E''] {χ : B →* ℤ_[p]ˣ}

omit [Pf F] [Pf E] in
theorem Mx_proj_j_eq_one (M : Mx χ g n F E) (q : F) : M.π (M.j q) = 1 := (M.ex _).2 ⟨q, rfl⟩
theorem exists_conj_action_markedExtension (M : Mx χ g n F E) : ∃ c : E → F ≃ₜ* F, ∀ e q, M.j (c e q) = e * M.j q * e⁻¹ := by
  have hc : ∀ (e : E) q, ∃ r, M.j r = e * M.j q * e⁻¹ := fun e q =>
    (M.ex _).1 (by rw [map_mul, map_mul, (M.ex _).2 ⟨q, rfl⟩, map_inv, mul_one, mul_inv_cancel])
  choose c hc using hc
  have hσc : ∀ e, Continuous (c e) := fun e => by
    rw [(M.j.continuous_toFun.isClosedEmbedding M.inj).isEmbedding.continuous_iff]
    have : (M.j.toFun ∘ c e) = fun q => e * M.j q * e⁻¹ := funext (hc e)
    rw [this]
    fun_prop
  exact ⟨fun e =>
    { toFun := c e
      invFun := c e⁻¹
      left_inv := fun q => M.inj (by rw [hc, hc]; group)
      right_inv := fun q => M.inj (by rw [hc, hc]; group)
      map_mul' := fun q r => M.inj (by rw [map_mul, hc, hc, hc, map_mul]; group)
      continuous_toFun := hσc e
      continuous_invFun := hσc e⁻¹ }, hc⟩
omit [Pf P] in
theorem map_oneParameter_eq_conj_mul (c : Multiplicative ℤ_[p] →ₜ* P) (c' : Multiplicative ℤ_[p] →ₜ* P') (α : P ≃ₜ* P') (u : ℤ_[p]) (q : P')
    (h : α (c (ofAdd 1)) = q * c' (ofAdd u) * q⁻¹) (t : ℤ_[p]) : α (c (ofAdd t)) = q * c' (ofAdd (u * t)) * q⁻¹ :=
  map_apply_ofAdd_eq_conj_of_one c c' α.toMulEquiv.toMonoidHom α.continuous_toFun u q h t
omit [Pf P] in
theorem map_oneParameter_eq_mul {c : Multiplicative ℤ_[p] →ₜ* P} {c' : Multiplicative ℤ_[p] →ₜ* P'} {α : P ≃ₜ* P'} {u : ℤ_[p]}
    (h : α (c (ofAdd 1)) = c' (ofAdd u)) (t : ℤ_[p]) : α (c (ofAdd t)) = c' (ofAdd (u * t)) := by
  have := map_oneParameter_eq_conj_mul c c' α u 1 (by rw [h, one_mul, inv_one, mul_one]) t
  rwa [one_mul, inv_one, mul_one] at this
variable {M : Mx χ g n F E} {r : B' →* E} (A : AddedCusp M r P E') (A' : AddedCusp M r P' E'')
omit [Pf E] [Pf B'] [Pf E'] [Pf P] in
theorem map_last_cusp_eq_one (t : ℤ_[p]) : A.φ (A.N.S.c (Fin.last n) (ofAdd t)) = 1 := by
  have h : A.N.S.c (Fin.last n) (ofAdd 1) ∈ (A.φ.toMonoidHom.ker : Set P) := by
    rw [A.ker]
    exact subset_closure (Subgroup.subset_normalClosure rfl)
  have := map_apply_ofAdd_eq_conj_of_one (A.N.S.c (Fin.last n)) (1 : Multiplicative ℤ_[p] →ₜ* F) A.φ.toMonoidHom A.φ.continuous_toFun 1 1 (by simpa using h) t
  simpa using this
omit [Pf E] [Pf B'] [Pf E'] [Pf P] [Pf E''] [Pf P'] in
theorem cusp_index_eq_of_isConj (cu : HyperbolicSurfaceCuspLemma) (hg : 2 < 2 * g + n) (k k' : Fin (n + 1))
    (h : IsConj (A'.φ (A'.N.S.c k' (ofAdd 1))) (A.φ (A.N.S.c k (ofAdd 1)))) : k' = k := by
  obtain ⟨-, -, H⟩ := cu p g n F M.S hg
  have ne : ∀ i, ¬ IsConj (M.S.c i (ofAdd 1)) 1 := fun i h => by
    rw [isConj_one_left] at h
    have := (H i).1 (h.trans (map_one _).symm)
    simp at this
  induction k using Fin.lastCases with
  | last =>
    induction k' using Fin.lastCases with
    | last => rfl
    | cast i' =>
      rw [map_last_cusp_eq_one] at h
      exact (ne _ ((A'.old i').trans h)).elim
  | cast i =>
    induction k' using Fin.lastCases with
    | last =>
      rw [map_last_cusp_eq_one] at h
      exact (ne _ ((A.old i).trans h.symm)).elim
    | cast i' => rw [((H i).2.2 i' 1 (((A'.old i').trans h).trans (A.old i).symm)).1]
omit [Pf E] [Pf B'] [Pf F] [Pf P] [Pf E'] in
theorem exists_conj_fixing_lastCusp (α : P ≃ₜ* P') (h : IsAddedCuspEquivariantIso A A' id ⊤ α) : ∃ (q : P') (α' : P ≃ₜ* P'), A'.φ q = 1 ∧ (∀ s, α s = q * α' s * q⁻¹) ∧ IsAddedCuspEquivariantIso A A' id ⊤ α' ∧
    α' (A.N.S.c (Fin.last n) (ofAdd 1)) = A'.N.S.c (Fin.last n) (ofAdd 1) := by
  obtain ⟨c', H'⟩ := exists_conj_action_markedExtension A'.N
  obtain ⟨h1, h2, ⟨q, h3, h3'⟩, h4⟩ := h
  have k : ∀ s, (α.trans (c' (A'.N.j q)⁻¹)) s = q⁻¹ * α s * q := fun s => A'.N.inj (by
    change A'.N.j (c' _ (α s)) = _
    rw [H', map_mul, map_mul, map_inv, inv_inv])
  have k2 : (α.trans (c' (A'.N.j q)⁻¹)) (A.N.S.c (Fin.last n) (ofAdd 1)) = A'.N.S.c (Fin.last n) (ofAdd 1) := by rw [k, h3']; group
  refine ⟨q, α.trans (c' (A'.N.j q)⁻¹), h3, fun s => by rw [k]; group, ⟨fun s => ?_, fun i => ?_, ⟨1, map_one _, by rw [k2]; group⟩, fun e he => ?_⟩, k2⟩
  · rw [k, map_mul, map_mul, map_inv, h3, h1, inv_one, one_mul, mul_one]
  · exact (h2 i).trans (isConj_iff.2 ⟨q⁻¹, by rw [k, inv_inv]⟩)
  · obtain ⟨e', e1, e2, e3⟩ := h4 e he
    refine ⟨(A'.N.j q)⁻¹ * e' * A'.N.j q, ?_, ?_, fun a s hs => ?_⟩
    · rw [map_mul, map_mul, map_inv, Mx_proj_j_eq_one, e1, inv_one, one_mul, mul_one]
    · rw [map_mul, map_mul, map_inv, A'.fj, h3, map_one, e2, inv_one, one_mul, mul_one]
    · rw [k, k, map_mul, map_mul, map_mul, map_mul, map_inv, ← e3 a s hs]
      group
omit [Pf B'] in
theorem Ev_unique_up_to_conj (cu : HyperbolicSurfaceCuspLemma) (gs : FilledCuspFiltrationLemma) (fy : FilteredGroupLemma1) (hg : 2 < 2 * g + n) (x : B') (hx : ¬ IsOfFinOrder (χ (M.π (r x)))) (α β : P ≃ₜ* P')
    (hα : IsAddedCuspEquivariantIso A A' id ⊤ α) (hβ : IsAddedCuspEquivariantIso A A' id ⊤ β) : ∃ q, A'.φ q = 1 ∧ ∀ s, β s = q * α s * q⁻¹ := by
  obtain ⟨qa, α', a0, a0', ⟨a1, a2, -, a4⟩, a3⟩ := exists_conj_fixing_lastCusp A A' α hα
  obtain ⟨qb, β', b0, b0', ⟨b1, b2, -, b4⟩, b3⟩ := exists_conj_fixing_lastCusp A A' β hβ
  suffices ∃ q, A'.φ q = 1 ∧ ∀ s, β' s = q * α' s * q⁻¹ by
    obtain ⟨q, h1, h2⟩ := this
    refine ⟨qb * q * qa⁻¹, by simp [h1, a0, b0], fun s => ?_⟩
    rw [b0', a0', h2]
    group
  obtain ⟨c, H⟩ := exists_conj_action_markedExtension A.N
  obtain ⟨c', H'⟩ := exists_conj_action_markedExtension A'.N
  obtain ⟨τ, Hτ⟩ := exists_conj_action_markedExtension M
  obtain ⟨-, -, cu'⟩ := cu p g (n + 1) P' A'.N.S (by omega)
  let X : FilledCuspSurfaceGroup p g n P' F := ⟨A'.N.S, A'.φ, hg, A'.onto, A'.ker⟩
  obtain ⟨D, Γ, hD, hΓ, -⟩ := gs p g n P' F X
  obtain ⟨e, e1, e2, e3⟩ := A.pt x
  obtain ⟨a, a5, a6, a7⟩ := a4 e trivial
  obtain ⟨b, b5, b6, b7⟩ := b4 e trivial
  have a8 : ∀ s, c' a (α' s) = α' (c e s) := fun s => A'.N.inj (by rw [H', a7 _ _ (H e s).symm])
  have b8 : ∀ s, c' b (β' s) = β' (c e s) := fun s => A'.N.inj (by rw [H', b7 _ _ (H e s).symm])
  rw [← H] at e3
  have a9 : c' a (A'.N.S.c (Fin.last n) (ofAdd 1)) = A'.N.S.c (Fin.last n) (ofAdd (χ (M.π (r x)) : ℤ_[p])) := by
    rw [← a3, a8, A.N.inj e3, map_oneParameter_eq_mul a3, one_mul]
  have b9 : c' b (A'.N.S.c (Fin.last n) (ofAdd 1)) = A'.N.S.c (Fin.last n) (ofAdd (χ (M.π (r x)) : ℤ_[p])) := by
    rw [← b3, b8, A.N.inj e3, map_oneParameter_eq_mul b3, one_mul]
  obtain ⟨z, hz⟩ := (A'.N.ex (b * a⁻¹)).1 (by rw [map_mul, map_inv, a5, b5, mul_inv_cancel])
  have hz' : ∀ s, c' b s = z * c' a s * z⁻¹ := fun s => A'.N.inj (by
    rw [map_mul, map_mul, map_inv, H', H', hz]
    group)
  obtain ⟨t, rfl⟩ := (cu' (Fin.last n)).2.1 z (by
    have := hz' (A'.N.S.c (Fin.last n) (ofAdd (((χ (M.π (r x)))⁻¹ : ℤ_[p]ˣ) : ℤ_[p])))
    rw [map_oneParameter_eq_mul a9, map_oneParameter_eq_mul b9, Units.mul_inv] at this
    exact mul_inv_eq_iff_eq_mul.1 this.symm)
  have g3 : (α'.symm.trans β') (A'.N.S.c (Fin.last n) (ofAdd 1)) = A'.N.S.c (Fin.last n) (ofAdd 1) := by
    change β' (α'.symm _) = _
    rw [← a3, α'.symm_apply_apply, a3, b3]
  have hγ : X.IsLastCuspAutomorphism ((α'.symm.trans β').toMulEquiv, 1, 1) := by
    refine ⟨(α'.symm.trans β').continuous_toFun, fun q => ?_, fun t => map_oneParameter_eq_mul g3 t, 1, fun i => ?_⟩
    · change A'.φ (β' (α'.symm q)) = A'.φ q
      rw [b1, ← a1, α'.apply_symm_apply]
    · have := (α'.symm.trans β').toMulEquiv.toMonoidHom.map_isConj (a2 i).symm
      refine (b2 i).trans ?_
      change IsConj (β' (α'.symm (α' _))) _ at this
      rw [α'.symm_apply_apply] at this
      exact this
  have hσ : X.IsLastCuspAutomorphism ((c' a).toMulEquiv, (τ (r x)).toMulEquiv, χ (M.π (r x))) := by
    refine ⟨(c' a).continuous_toFun, fun q => M.inj ?_, fun t => map_oneParameter_eq_mul a9 t, ?_⟩
    · change M.j (A'.φ (c' a q)) = M.j (τ (r x) (A'.φ q))
      rw [Hτ, ← A'.fj, H', map_mul, map_mul, map_inv, A'.fj, a6, e2]
    · choose s hs using (A'.N.mark a _ (H' a)).1
      rw [a5, id, e1] at hs
      refine ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 fun i i' h => ?_), hs⟩
      have h1 := hs i
      rw [h] at h1
      have := (c' a).symm.toMulEquiv.toMonoidHom.map_isConj (h1.symm.trans (hs i'))
      change IsConj ((c' a).symm (c' a _)) ((c' a).symm (c' a _)) at this
      rw [(c' a).symm_apply_apply, (c' a).symm_apply_apply] at this
      exact ((cu' i').2.2 i 1 this).1
  let γ : D := ⟨_, (hD _).2 hγ⟩
  let σ : D := ⟨_, (hD _).2 hσ⟩
  have k : ∀ j, γ * σ * γ⁻¹ * σ⁻¹ ∈ Γ.H j := (hΓ _).2 ⟨toAdd t, by
    change γ.1 * σ.1 * γ.1⁻¹ * σ.1⁻¹ = _
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    refine Prod.ext (MulEquiv.ext fun s => ?_) (Prod.ext (mul_one _).symm (mul_one _).symm)
    obtain ⟨s, rfl⟩ := α'.surjective s
    change β' (α'.symm (c' a (α' s))) = A'.N.S.c (Fin.last n) t * c' a (β' (α'.symm (α' s))) * (A'.N.S.c (Fin.last n) t)⁻¹
    rw [a8, α'.symm_apply_apply, α'.symm_apply_apply, ← hz', b8]⟩
  obtain ⟨t', ht⟩ := (hΓ γ).1 fun j => Γ.anti j (fy p D F _ _ Γ γ σ j (by rw [Γ.one]; exact ⟨rfl, rfl⟩) hx (k _))
  refine ⟨X.c t', map_last_cusp_eq_one A' t', fun s => ?_⟩
  have : β' (α'.symm (α' s)) = X.c t' * α' s * (X.c t')⁻¹ := congrArg (fun z : MulAut P' × MulAut F × ℤ_[p]ˣ => z.1 (α' s)) ht
  rwa [α'.symm_apply_apply] at this
end

end ProPGrothendieck.CuspidalExtension
