import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CommutatorTraces
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.SurfaceGroups

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open PowerSeries ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
section
variable {k T : Type} (C : Type) [Field k] [Field C] [Algebra k C] {S : Subalgebra k (T → k)}
variable (S) in
def constantExtensionSpan₂ : Submodule C (T → C) := Submodule.span C (Set.range fun f : S => algebraMap k C ∘ f.1)
theorem exists_linearMap_extending_algHom (a : S →ₐ[k] k) : ∃ e : (T → C) →ₗ[C] C, ∀ f : S, e (algebraMap k C ∘ f.1) = algebraMap k C (a f) := by
  obtain ⟨e, he⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker (Finsupp.linearCombination C fun f : S => algebraMap k C ∘ f.1)).ge
    ((Submodule.mem_dualAnnihilator (Finsupp.linearCombination C fun f : S => algebraMap k C (a f))).2 fun v h => (Module.forall_dual_apply_eq_zero_iff k _).1 fun τ => by
      have : ∑ f ∈ v.support, τ (v f) • f = 0 := Subtype.ext (funext fun x => by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, mul_comm (v _), ← Algebra.smul_def, mul_comm] using congrArg τ (congrFun h x))
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, mul_comm (v _), ← Algebra.smul_def, mul_comm] using congrArg a this)
  exact ⟨e, fun f => by simpa using LinearMap.congr_fun he (Finsupp.single f 1)⟩
def constantExtensionPoint (a : S →ₐ[k] k) : (T → C) →ₗ[C] C := (exists_linearMap_extending_algHom C a).choose
theorem constantExtensionPoint_algebraMap_comp (a : S →ₐ[k] k) (f : S) : constantExtensionPoint C a (algebraMap k C ∘ f.1) = algebraMap k C (a f) := (exists_linearMap_extending_algHom C a).choose_spec f
theorem algebraMap_comp_mem_constantExtensionSpan (f : S) : algebraMap k C ∘ f.1 ∈ constantExtensionSpan₂ C S := Submodule.subset_span ⟨f, rfl⟩
variable {C} {F G : T → C}
theorem exists_sum_of_mem_constantExtensionSpan (h : F ∈ constantExtensionSpan₂ C S) : ∃ (n : ℕ) (c : Fin n → C) (f : Fin n → S), F = ∑ i, c i • algebraMap k C ∘ (f i).1 := by
  obtain ⟨n, c, g, e⟩ := Submodule.mem_span_set'.1 h
  choose f hf using fun i => (g i).2
  exact ⟨n, c, f, e.symm.trans (Finset.sum_congr rfl fun i _ => by rw [← hf])⟩
theorem exists_linearMap_comp_constantExtensionPoint (h : F ∈ constantExtensionSpan₂ C S) (τ : C →ₗ[k] k) : ∃ f : S, f.1 = τ ∘ F ∧ ∀ a, τ (constantExtensionPoint C a F) = a f := by
  obtain ⟨n, c, f, rfl⟩ := exists_sum_of_mem_constantExtensionSpan h
  have e : ∀ c y, τ (c * algebraMap k C y) = τ c * y := fun c y => by rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  exact ⟨∑ i, τ (c i) • f i, funext fun x => by simp [e], fun a => by simp [constantExtensionPoint_algebraMap_comp, e]⟩
end
section
variable {k C Q : Type} [Field k] [TopologicalSpace k] [Field C] [Algebra k C] [Group Q] [TopologicalSpace Q] {a b d : MetabelianPolynomialFunctions k Q →ₐ[k] k} {F : Q → C}
omit [TopologicalSpace Q] in
theorem foldr_difference_comp {A B R : Type} [AddCommGroup A] [AddCommGroup B] [Group R] (τ : A →+ B) (κ : R →* Q) (f : Q → A) (l : List R) :
    l.foldr (fun x g y => g (x * y) - g y) (τ ∘ f ∘ κ) = τ ∘ (l.map κ).foldr (fun x g y => g (x * y) - g y) f ∘ κ := by
  induction l with
  | nil => rfl
  | cons x l i => exact funext fun y => by simp [i]
end
section
variable (p : ℕ) [Fact p.Prime]
def ujF (T : Type) : Subalgebra ℚ_[p] (T → ℂ_[p]) where
  carrier := {f | ∃ V : Submodule ℚ_[p] ℂ_[p], V.FG ∧ ∀ x, f x ∈ V}
  mul_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul c, fun x => Submodule.mul_mem_mul (b x) (d x)⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.sup c, fun x => Submodule.add_mem_sup (b x) (d x)⟩
  algebraMap_mem' _ := ⟨_, Submodule.fg_span_singleton _, fun _ => Submodule.mem_span_singleton_self _⟩
variable {p} {Q : Type} [Group Q] [TopologicalSpace Q] {D : Set Q} (fX : D.Finite) (dX : Dense (Subgroup.closure D : Set Q))
include fX dX
theorem mem_of_coboundary_mem_of_continuous {f : Q → ℂ_[p]} (c : Continuous f) (h : (fun z : Q × Q => f (z.1 * z.2) - f z.1 - f z.2) ∈ ujF p (Q × Q)) : f ∈ ujF p Q := by
  obtain ⟨V, a, b⟩ := h
  have g := a.sup (Submodule.fg_span (fX.image f))
  replace b := fun x y => Submodule.mem_sup_left (T := Submodule.span ℚ_[p] (f '' D)) (b (x, y))
  have := Module.Finite.iff_fg.2 g
  have o := neg_mem (b 1 1)
  refine ⟨_, g, fun x => dX.induction (fun y m => ?_) ((Submodule.closed_of_finiteDimensional _).preimage c) x⟩
  induction m using Subgroup.closure_induction with
  | mem y m => exact Submodule.mem_sup_right (Submodule.subset_span ⟨y, m, rfl⟩)
  | one => simpa using o
  | mul y z _ _ u v => simpa using add_mem (add_mem (b y z) v) u
  | inv y _ u => simpa using sub_mem (sub_mem o u) (b y y⁻¹)
variable {l : Q → ℂ_[p]} {c : Q → ℂ_[p]⟦X⟧}
omit fX dX in
theorem coeff_exp_series (u : ℂ_[p]) (n : ℕ) : coeff n (ex u) = ((n.factorial : ℚ_[p])⁻¹) • u ^ n := by
  simp [ex, coeff_rescale, Algebra.smul_def, mul_comm]
theorem coeff_formal_cocycle_mem_ujF (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (h : IsFormalCocycle l c) (n : ℕ) : (fun x => coeff n (c x)) ∈ ujF p Q := by
  have hl : l ∈ ujF p Q := mem_of_coboundary_mem_of_continuous fX dX (continuousOn_univ.1 z.2.1) ⟨⊥, Submodule.fg_bot, fun _ => by simp [(z.2.2.2 _ trivial _ trivial).2]⟩
  induction n using Nat.strong_induction_on with
  | _ n i =>
  refine mem_of_coboundary_mem_of_continuous fX dX (h.1 n) ?_
  have : (fun z : Q × Q => coeff n (c (z.1 * z.2)) - coeff n (c z.1) - coeff n (c z.2)) =
      ∑ j ∈ Finset.range n, ((n - j).factorial : ℚ_[p])⁻¹ • (l ∘ Prod.fst) ^ (n - j) * ((fun x => coeff j (c x)) ∘ Prod.snd) := funext fun z => by
    rw [h.2, map_add, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
    simp [coeff_exp_series, mul_comm]
  rw [this]
  exact sum_mem fun j m => mul_mem (Subalgebra.smul_mem _ (pow_mem (hl.imp fun _ o => ⟨o.1, fun _ => o.2 _⟩) _) _) ((i j (Finset.mem_range.1 m)).imp fun _ o => ⟨o.1, fun _ => o.2 _⟩)
theorem coeff_formal_cocycle_mem_polynomial_span (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (h : IsFormalCocycle l c) (n : ℕ) : (fun x => coeff n (c x)) ∈ constantExtensionSpan₂ ℂ_[p] (MetabelianPolynomialFunctions (PadicAlgCl p) Q) := by
  obtain ⟨V, a, b⟩ := coeff_formal_cocycle_mem_ujF fX dX z h n
  have := Module.Finite.iff_fg.2 a
  let e := Module.finBasis ℚ_[p] V
  choose τ hτ using fun i => (e.coord i).exists_extend
  have t : ∀ i x, τ i (coeff n (c x)) = e.coord i ⟨_, b x⟩ := fun i x => LinearMap.congr_fun (hτ i) ⟨_, b x⟩
  have dv : ∀ x, X ∣ ex (l x) - 1 := fun x => X_dvd_iff.2 (by rw [← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_exp_series]; simp)
  have fo : ∀ L : List Q, ∃ A B, X ^ (L.length - 1) ∣ A ∧ X ^ L.length ∣ B ∧ L.foldr (fun x g y => g (x * y) - g y) c = fun y => A + B * c y := fun L => by
    induction L with
    | nil => exact ⟨0, 1, by simp, by simp, by simp⟩
    | cons x L i =>
      obtain ⟨A, B, -, i, e⟩ := i
      exact ⟨B * c x, B * (ex (l x) - 1), i.mul_right _, by rw [List.length_cons, pow_succ]; exact mul_dvd_mul i (dv x), funext fun y => by simp only [List.foldr_cons, e, h.2]; ring⟩
  let f : Q →* Multiplicative ℂ_[p] := .mk' (fun x => .ofAdd (l x)) fun x y => by simp [(z.2.2.2 x trivial y trivial).2]
  let g : commutator Q →* Multiplicative ℂ_[p]⟦X⟧ := .mk' (fun x => .ofAdd (c x)) fun x y => by
    have : l x = 0 := Abelianization.commutator_subset_ker f x.2
    simp [h.2, this, ex]
  have c0 : ∀ u ∈ ⁅commutator Q, commutator Q⁆, c u = 0 := fun u m => by
    rw [← Subgroup.map_subtype_commutator] at m
    obtain ⟨v, m, rfl⟩ := m
    exact Abelianization.commutator_subset_ker g m
  let w : _ → MetabelianPolynomialFunctions (PadicAlgCl p) Q := fun i => ⟨fun x => algebraMap ℚ_[p] _ (τ i (coeff n (c x))), Algebra.subset_adjoin ⟨by
    simp only [t]
    exact (continuous_algebraMap _ _).comp ((e.coord i).continuous_of_finiteDimensional.comp ((h.1 n).subtype_mk _)), ⟨n + 2, fun L o => by
      obtain ⟨A, B, a1, a2, a3⟩ := fo L
      refine (foldr_difference_comp (((algebraMap ℚ_[p] (PadicAlgCl p)).toAddMonoidHom.comp (τ i).toAddMonoidHom).comp (coeff n).toAddMonoidHom) (.id Q) c L).trans (funext fun y => ?_)
      rw [o] at a1 a2
      simp [a3, X_pow_dvd_iff.1 a1 n (by omega), X_pow_dvd_iff.1 (a2.mul_right (c y)) n (by omega)]⟩, fun u m x => by simp [h.2, c0 u m]⟩⟩
  rw [show (fun x => coeff n (c x)) = ∑ i, (e i).1 • algebraMap _ ℂ_[p] ∘ (w i).1 from funext fun x => by
    refine (congrArg V.subtype (e.sum_repr ⟨_, b x⟩).symm).trans ?_
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Algebra.smul_def, mul_comm, ← Module.Basis.coord_apply, ← t]; rfl]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (algebraMap_comp_mem_constantExtensionSpan _ _)
omit fX dX in
theorem isFormalCocycle_zero_const (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : IsFormalCocycle 0 fun x => C (l x) :=
  ⟨fun n => by simp only [coeff_C]; split_ifs; exacts [continuousOn_univ.1 z.2.1, continuous_const], fun x y => by simp [(z.2.2.2 x trivial y trivial).2, ex]⟩
theorem hom_mem_constantExtensionSpan (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : l ∈ constantExtensionSpan₂ ℂ_[p] (MetabelianPolynomialFunctions (PadicAlgCl p) Q) := by
  simpa using coeff_formal_cocycle_mem_polynomial_span fX dX (d1_zero ⊤) (isFormalCocycle_zero_const z) 0
variable {a b d : MetabelianPolynomialFunctions (PadicAlgCl p) Q →ₐ[PadicAlgCl p] PadicAlgCl p}
end
end ProPGrothendieck.HyperbolicCurves
