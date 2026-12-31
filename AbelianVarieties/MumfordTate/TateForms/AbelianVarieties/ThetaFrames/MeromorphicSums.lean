import AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.Defs
import AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.Jets
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Holomorphic.Osgood

open Complex Matrix Filter Topology

namespace MumfordTateTateForms.AH

variable {g : ℕ} {O : Mat ℂ (g + g)} {T H G s φ ψ : (Fin g → ℂ) → ℂ} {U D : Set (Fin g → ℂ)}

theorem analyticOnNhd_of_differentiableAt_isOpen (o : IsOpen U) (h : ∀ z ∈ U, DifferentiableAt ℂ H z) : AnalyticOnNhd ℂ H U :=
  Abc.Holomorphic.analyticOnNhd_of_differentiableOn o fun z hz => (h z hz).differentiableWithinAt

theorem differentiableAt_partialDeriv_of_isOpen (o : IsOpen U) (h : ∀ z ∈ U, DifferentiableAt ℂ H z) (i) :
    ∀ z ∈ U, DifferentiableAt ℂ (pd i H) z := fun z hz =>
  (((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Fin g → ℂ)).analyticAt _).comp
    (analyticOnNhd_of_differentiableAt_isOpen o h z hz).fderiv).differentiableAt

theorem differentiable_partialDeriv (h : Differentiable ℂ H) (i) : Differentiable ℂ (pd i H) := fun z =>
  differentiableAt_partialDeriv_of_isOpen isOpen_univ (fun z _ => h z) i z trivial

theorem isOpen_setOf_entire_ne_zero (h : Differentiable ℂ T) : IsOpen {z | T z ≠ 0} :=
  isOpen_ne_fun h.continuous continuous_const

theorem dense_ne_zero_of_differentiable₃ (h : Differentiable ℂ T) (n : T ≠ 0) : Dense {z | T z ≠ 0} := by
  refine dense_iff_inter_open.2 fun V o ⟨x, hx⟩ => by_contra fun e => n (funext fun z => ?_)
  refine (analyticOnNhd_of_differentiableAt_isOpen isOpen_univ fun z _ => h z).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ x) ?_ (Set.mem_univ z)
  filter_upwards [o.mem_nhds hx] with y hy
  exact by_contra fun k => e ⟨y, hy, k⟩

theorem mul_ne_zero_of_differentiable₂ (h : Differentiable ℂ T) (h' : Differentiable ℂ s) (n : T ≠ 0) (n' : s ≠ 0) :
    (fun z => T z * s z) ≠ 0 := by
  obtain ⟨z, a, b⟩ := (dense_ne_zero_of_differentiable₃ h n).inter_open_nonempty _ (isOpen_setOf_entire_ne_zero h') (Function.ne_iff.1 n')
  exact Function.ne_iff.2 ⟨z, mul_ne_zero b a⟩

theorem partialDeriv_const_mul₂ {z} (h : DifferentiableAt ℂ G z) (c : ℂ) (i) :
    pd i (fun v => c * G v) z = c * pd i G z := by
  rw [pd, pd, fderiv_const_mul h]; simp

noncomputable def fa (O : Mat ℂ (g + g)) (d : ℂ) (l : Fin (g + g) → ℤ) (v : Fin g → ℂ) : ℂ :=
  exp (d * ((bot O *ᵥ zc l) ⬝ᵥ (v + (1 / 2 : ℂ) • top O *ᵥ zc l)))

def ThetaFrameFunctionCondition (O : Mat ℂ (g + g)) (d M : ℕ) (G : (Fin g → ℂ) → ℂ) : Prop :=
  Differentiable ℂ G ∧ ∀ (l : Fin (g + g) → ℤ) v,
    G (v + top O *ᵥ zc (M • l)) = fa O d (M • l) v * G v

variable {d d' M M' : ℕ}

theorem ThetaFrameFunctionCondition.mul (h : ThetaFrameFunctionCondition O d M G) (h' : ThetaFrameFunctionCondition O d' M s) : ThetaFrameFunctionCondition O (d + d') M fun v => G v * s v :=
  ⟨h.1.mul h'.1, fun l v => by
    simp only [h.2, h'.2, fa, Nat.cast_add, add_mul, exp_add]; ring⟩

theorem ThetaFrameFunctionCondition.const (c : ℂ) : ThetaFrameFunctionCondition O 0 M fun _ => c := ⟨by fun_prop, fun l v => by simp [fa]⟩

theorem ThetaFrameFunctionCondition.up (h : ThetaFrameFunctionCondition O d M G) (M' : ℕ) : ThetaFrameFunctionCondition O d (M * M') G :=
  ⟨h.1, fun l v => by rw [mul_smul, h.2]⟩

def Mer (O : Mat ℂ (g + g)) (U : Set (Fin g → ℂ)) (φ : (Fin g → ℂ) → ℂ) : Prop :=
  ∃ d M G s, M ≠ 0 ∧ ThetaFrameFunctionCondition O d M G ∧ ThetaFrameFunctionCondition O d M s ∧ s ≠ 0 ∧ ∀ v ∈ U, s v * φ v = G v

theorem Mer.const (c : ℂ) : Mer O U fun _ => c :=
  ⟨0, 1, _, _, one_ne_zero, .const c, .const 1, one_ne_zero, fun _ _ => one_mul c⟩

theorem Mer.mul (h : Mer O U φ) (h' : Mer O U ψ) : Mer O U fun v => φ v * ψ v := by
  obtain ⟨d, M, G, s, a, b, c, n, e⟩ := h
  obtain ⟨d', M', G', s', a', b', c', n', e'⟩ := h'
  exact ⟨_, _, _, _, mul_ne_zero a a', (b.up M').mul (mul_comm M M' ▸ b'.up M),
    (c.up M').mul (mul_comm M M' ▸ c'.up M), mul_ne_zero_of_differentiable₂ c.1 c'.1 n n', fun v hv => by
      rw [← e v hv, ← e' v hv]; ring⟩

end MumfordTateTateForms.AH
