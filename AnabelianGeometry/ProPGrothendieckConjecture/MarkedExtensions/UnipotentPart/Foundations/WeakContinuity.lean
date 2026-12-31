import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter Module Submodule LinearMap
section
variable {K X V V' V'' : Type} [NormedField K] [TopologicalSpace X] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] [AddCommGroup V''] [Module K V'']
variable (K) in
def IsWeaklyContinuous (c : X → V) : Prop := ∀ l : Dual K V, Continuous fun x => l (c x)
theorem IsWeaklyContinuous.lin {c : X → V} (h : IsWeaklyContinuous K c) (f : V →ₗ[K] V') : IsWeaklyContinuous K fun x => f (c x) := fun l => h (l ∘ₗ f)
theorem IsWeaklyContinuous.co {Y : Type} [TopologicalSpace Y] {c : X → V} (h : IsWeaklyContinuous K c) {f : Y → X} (hf : Continuous f) : IsWeaklyContinuous K fun y => c (f y) := fun l => (h l).comp hf
theorem IsWeaklyContinuous.sub {c d : X → V} (h : IsWeaklyContinuous K c) (h' : IsWeaklyContinuous K d) : IsWeaklyContinuous K fun x => c x - d x := fun l => by simp only [map_sub]; exact (h l).sub (h' l)
theorem weaklyContinuous_const (v : V) : IsWeaklyContinuous K fun _ : X => v := fun _ => continuous_const
variable [Module.Finite K V]
theorem weaklyContinuous_linearMap_of_apply {f : X → V →ₗ[K] V'} (h : ∀ v, IsWeaklyContinuous K fun x => f x v) : IsWeaklyContinuous K f := fun l => by
  refine (continuous_finsetSum .univ fun i _ => (h (finBasis K V i)).lin (smulRightₗ ((finBasis K V).coord i)) l).congr fun x => ?_
  rw [← map_sum]
  exact congrArg l ((finBasis K V).ext fun j => by simp [Finsupp.single_apply])
omit [Module.Finite K V] in
theorem w_ev {A : End K V} {v : V} {a : K} (z : v ≠ 0) (h : A v = a • v) : A.HasEigenvalue a := End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 h, z⟩
end
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} {U : Subgroup E} {V V' : Type} [AddCommGroup V] [Module (PadicAlgCl p) V] [AddCommGroup V'] [Module (PadicAlgCl p) V']
  {ρ : U →* End (PadicAlgCl p) V} {ρ' : U →* End (PadicAlgCl p) V'}
theorem sh_iff : W.IsSheafRepresentation ρ ↔ IsOpen (U : Set E) ∧ Module.Finite (PadicAlgCl p) V ∧ IsWeaklyContinuous (PadicAlgCl p) ρ ∧ ∀ᶠ x : U in nhds 1, x.1 ∈ W.Z → ρ x = 1 :=
  and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ⟨weaklyContinuous_linearMap_of_apply fun v => by simpa using IsWeaklyContinuous.sub (h v).1 (weaklyContinuous_const (-v)),
    (eventually_all.2 fun i => (h (finBasis _ V i)).2).mono fun x a b => (finBasis _ V).ext fun i => sub_eq_zero.1 (a i b)⟩,
    fun h v => ⟨(h.1.lin (applyₗ v)).sub (weaklyContinuous_const v), h.2.mono fun x a b => by simp [a b]⟩⟩
theorem sh_of (h : W.IsSheafRepresentation ρ) (i : V' →ₗ[(PadicAlgCl p)] V) (r : V →ₗ[(PadicAlgCl p)] V') (e : ∀ x, ρ' x = r ∘ₗ ρ x ∘ₗ i) : W.IsSheafRepresentation ρ' := by
  obtain ⟨a, _, b, c⟩ := sh_iff.1 h
  have o : ∀ v, r (i v) = v := fun v => by simpa using (LinearMap.congr_fun (e 1) v).symm
  have := Module.Finite.of_surjective r fun v => ⟨_, o v⟩
  exact sh_iff.2 ⟨a, this, weaklyContinuous_linearMap_of_apply fun v => by simpa [e] using (b.lin (applyₗ (i v))).lin r, c.mono fun x u v => LinearMap.ext fun y => by simp [e, u v, o]⟩
theorem sh_sub (h : W.IsSheafRepresentation ρ) (i : V' →ₗ[(PadicAlgCl p)] V) (hi : Function.Injective i) (e : ∀ x, ρ x ∘ₗ i = i ∘ₗ ρ' x) : W.IsSheafRepresentation ρ' :=
  (i.exists_leftInverse_of_injective (ker_eq_bot.2 hi)).elim fun r u => sh_of h i r fun x => by rw [e, ← comp_assoc, u, id_comp]
theorem sh_quo (h : W.IsSheafRepresentation ρ) (t : V →ₗ[(PadicAlgCl p)] V') (ht : Function.Surjective t) (e : ∀ x, t ∘ₗ ρ x = ρ' x ∘ₗ t) : W.IsSheafRepresentation ρ' :=
  (t.exists_rightInverse_of_surjective (range_eq_top.2 ht)).elim fun r u => sh_of h r t fun x => by rw [← comp_assoc, e, comp_assoc, u, comp_id]
omit [TopologicalSpace E] in
theorem w_ne (x : U) {v : V} {a : PadicAlgCl p} (z : v ≠ 0) (h : ρ x v = a • v) : a ≠ 0 ∧ ρ x⁻¹ v = a⁻¹ • v := by
  have e : v = a • ρ x⁻¹ v := by rw [← map_smul, ← h, ← End.mul_apply, ← map_mul]; simp
  have : a ≠ 0 := fun c => z (by rw [e, c, zero_smul])
  exact ⟨this, (eq_inv_smul_iff₀ this).2 e.symm⟩
end ProPGrothendieck.MarkedExtensions₂.B
