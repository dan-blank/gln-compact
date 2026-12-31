import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.FiniteOrderCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus

noncomputable section
namespace ProPGrothendieck.CurveTowers.M
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.CurveTowers.G Module
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {K κ Ω E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (Qb p) Ω] [Group E] [TopologicalSpace E] {Y : ClosedProPSurfaceGroup p}
theorem ci_core (p2 : p ≠ 2) [IsAlgClosed κ] {G A H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [AddCommGroup H] [Module ℂ_[p] H]
    {C : Fin 1 → IntermediateField (Qb p) Ω} {V : Submodule ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)} {Z} (π : E → κ → κ) (η : E →* End ℂ_[p] H) (ι : κ →+* Qb p) (mot : Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ → AbsoluteGenusZero.IsCutOutOfCurves π η Z)
    (f : G →* E) (π' : G →* RingAut (Qb p)) (τ : G → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)) (Φ : H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p C) (cf : Continuous f) (op : ∀ z, IsOpen {γ | π' γ z = z}) (pa : ∀ γ z, ι (π (f γ) z) = π' γ (ι z))
    (inj : Function.Injective Φ) (rg : Φ.range = V) (eq : ∀ γ l, Φ (η (f γ) l) = τ γ (Φ l)) (T : ∀ η' : G →* End ℂ_[p] V, (∀ γ l, (η' γ l).1 = τ γ l) → Algebra.adjoin ℂ_[p] (Set.range η') = ⊤ ∧
      ∀ (F : Type) [Field F] [Algebra (Qb p) F] [IsAlgClosed F] (r : ℕ) (D : Fin r → IntermediateField (Qb p) F) ε B, AbsoluteGenusZero.IsCurveMotiveRealization D (fun γ => π' γ) η' Z ε B → ∃ A ∈ Submodule.span ℂ_[p] B, A ≠ 0 ∧
        ∃ (J : Finset Ω) (J' : Finset F), ∀ g s ρ s' ρ', AbsoluteGenusZero.IsCurvePermutingAction C g 1 s ρ → AbsoluteGenusZero.IsCurvePermutingAction D g 1 s' ρ' → (∀ z ∈ J, s 0 z = z) → (∀ i, ∀ z ∈ J', z ∈ D i → s' i z = z) → ∀ l l', l'.1 = ρ l.1 → A l' = ρ' (A l))
    (a : A →* E) (g : A →* RingAut (Qb p)) (φ : A → RingAut Ω) (ca : Continuous a) (og : ∀ z, IsOpen {γ | g γ z = z}) (pg : ∀ γ z, ι (π (a γ) z) = g γ (ι z)) (oφ : ∀ z, ∀ᶠ x in 𝓝 1, φ x z = z) :
    ∀ᶠ x in 𝓝 1, ∀ ρ, AbsoluteGenusZero.IsCurvePermutingAction C (g x) 1 (fun _ => φ x) ρ → ∀ l l', Φ l' = ρ (Φ l) → l' = η (a x) l := by
  obtain ⟨β, hβ⟩ := AbsoluteGenusZero.exists_linearEquiv_of_injective_range_eq inj rg
  obtain ⟨η', h', h₂, a'⟩ := AbsoluteGenusZero.conj_action_intertwines_and_adjoin_eq_top β η f
  obtain ⟨t, b⟩ := T (η'.comp f) fun γ => β.surjective.forall.2 fun l => (congrArg Subtype.val (h₂ (f γ) l)).trans ((hβ _).trans ((eq γ l).trans (congrArg (τ γ) (hβ l).symm)))
  obtain ⟨F, _, _, _, r, D, ε, B, W⟩ := AbsoluteGenusZero.of_bv (AbsoluteGenusZero.homsConstantFieldExtension_of AbsoluteGenusZero.completeCurveMapsFreeValues_holds) p κ E H _ π η _ ι β.symm p2 (mot (a' t))
  have m := W _ f π' (η'.comp f) cf op pa fun t l => h' (f t) l
  obtain ⟨X, x1, x2, J, J', x3⟩ := b F r D ε B m
  obtain ⟨_, _, ρ₁, -, m, -⟩ := m
  have i := ci_inj t (fun γ => ci_span (m γ).2.2 x1) x2
  obtain ⟨σ, s, ρ', w₀, w, -⟩ := W A a g (η'.comp a) ca og pg fun t l => h' (a t) l
  have ev : ∀ i, ∀ z ∈ D i, ∀ᶠ x in 𝓝 (1 : A), σ x i = i ∧ s x i z = z := fun i z n => ((w₀ i).2 z n).1.mem_nhds ⟨by rw [map_one]; rfl, by
    have := ((w₀ i).2 z n).2 1 1
    rw [mul_one, map_one, Equiv.Perm.one_apply] at this
    exact (s 1 i).injective this.symm⟩
  filter_upwards [eventually_all.2 fun i => ev i 0 (zero_mem _), eventually_all.2 fun i => (eventually_all_finset J').2 fun z _ => eventually_imp_distrib_left.2 (ev i z),
    (eventually_all_finset J).2 fun z _ => oφ z] with x e1 e2 e3 ρ sy l l' e
  have y := (w x).1
  rw [show σ x = 1 from Equiv.ext fun i => (e1 i).1] at y
  refine β.injective ((i ((x3 _ _ _ _ _ sy y e3 (fun i z n k => (e2 i z n k).2) (β l) (β l') (by rw [hβ, hβ, e])).trans (LinearMap.congr_fun (ci_span (w x).2.2 x1) _).symm)).trans (h₂ _ _))
theorem ci_res {O : Type} [Group O] [TopologicalSpace O] {ψ : O →* ℂ_[p]} {H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])} (hH : ∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ d x, l (MulAut.conjNormal d x) = ψ d * l x)
    {c} (m : c ∈ IR.ContinuousTwistedCocycles ψ) : c ∘ Subtype.val ∈ H := (Submodule.span_le (p := H.comap (LinearMap.funLeft _ _ Subtype.val))).2 (fun c m => (hH _).2
  ⟨⟨m.1.comp continuous_subtype_val, fun x y => (m.2 x y).trans (by rw [show ψ x = 1 from x.2, one_mul]; rfl), by simp⟩, fun d x => by
    have := m.2 (MulAut.conjNormal d x).1 d
    rw [show ψ _ = 1 from (MulAut.conjNormal d x).2, one_mul, show (MulAut.conjNormal d x).1 * d = d * x by simp, m.2, add_comm] at this
    exact (add_right_cancel this).symm⟩) m
end ProPGrothendieck.CurveTowers.M
