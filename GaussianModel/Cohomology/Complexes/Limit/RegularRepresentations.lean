import GaussianModel.Cohomology.Complexes.Limit.Main
import GaussianModel.Cohomology.Complexes.Limit.Kernel
import GaussianModel.Cohomology.Window.Main

namespace GaussianCohomology.Window
open Filter Topology Function RamanujanBound Variety Cut.Limit

variable {k ι L B : Type} [Field k] {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] [∀ i, Norm (R i)] [∀ i, Neumann (R i)]
  [Ring L] [Algebra k L] [Norm L] [Neumann L] (U : Ultrafilter ι) (π : (∀ i, R i) →ₐ[k] L) {X : Variety k} [X.Projective] [Ring B] [Algebra k B] (W : Window X B)

theorem lim_cl {ρ : ∀ i, B →ₐ[k] R i} {t : ∀ i, R i} (h : ∀ i, W.Regular (ρ i) (t i)) {σ : B →ₐ[k] L} (e : ∀ b, π (ρ · b) = σ b) :
    W.Regular σ (π t) ∧ ClassSpace.Lim U π (fun i => W.cl (ρ i) (t i)) (W.cl σ (π t)) := by
  obtain rfl : π.comp (.pi ρ) = σ := AlgHom.ext e
  have c b : Commute t (AlgHom.pi ρ b) := funext fun i => (h i).commute b
  have r : W.test.Regular (.ideal (.pi ρ) t c) := fun v z => by
    let p i (x : WindowAlgebraModule.ideal (.pi ρ) t c) : WindowAlgebraModule.ideal (ρ i) (t i) (h i).commute :=
      ⟨x.1 i, Submodule.mem_span_singleton.2 (have ⟨a, e⟩ := Submodule.mem_span_singleton.1 x.2; ⟨a i, congrFun e i⟩)⟩
    have m i v j : (WindowAlgebraModule.mat _ W.test.mat (fun a => p i (v a)) j).1 = (WindowAlgebraModule.mat (.ideal (.pi ρ) t c) W.test.mat v j).1 i := by simp [WindowAlgebraModule.mat_apply]; rfl
    choose w e using fun i => (h i).out (fun a => p i (v a)) (funext fun j => Subtype.ext (by rw [m, z]; rfl))
    choose a ha using fun i j => Submodule.mem_span_singleton.1 (w i j).2
    exact ⟨fun j => ⟨fun i => (w i j).1, Submodule.mem_span_singleton.2 ⟨(a · j), funext (ha · j)⟩⟩,
      funext fun j => Subtype.ext (funext fun i => (m ..).symm.trans congr(($(e i) j).1))⟩
  have s j := isSheaf_rep (W.isKernel j) ⟨inferInstance, inferInstance⟩ r
  have reg : W.Regular (π.comp (.pi ρ)) (π t) := ⟨_, (extends_ideal π c).choose_spec.regular r⟩
  simp only [fun i => W.cl_def (h i).commute, W.cl_def reg.commute, clMod, ← Int.cast_smul_eq_zsmul ℝ]
  exact ⟨reg, .sum fun j _ => .smul (.twist (.of_sheaf (s j) (fun i => ((extends_ideal (Pi.evalAlgHom k R i) c).choose_spec.like _).cl)
    ((extends_ideal π c).choose_spec.like _).cl) _) _⟩

open Neumann.Ultra (alg mk_eq_mk)

theorem tendsto_cl_sub {l : Filter ι} {ρ ρ' : ∀ i, B →ₐ[k] R i} {t t' : ∀ i, R i} (h : ∀ i, W.Regular (ρ i) (t i)) (h' : ∀ i, W.Regular (ρ' i) (t' i))
    (n : ∀ b, Tendsto (fun i => ‖ρ i b - ρ' i b‖) l (𝓝 0)) (n' : Tendsto (fun i => ‖t i - t' i‖) l (𝓝 0)) :
    Tendsto (fun i => ‖W.cl (ρ i) (t i) - W.cl (ρ' i) (t' i)‖) l (𝓝 0) := (tendsto_iff_ultrafilter ..).2 fun U le =>
  (W.lim_cl U (alg U k) h (σ := (alg U k).comp (.pi ρ')) fun b => (mk_eq_mk U).2 ((n b).mono_left le)).2.tendsto_sub
    ((show alg U k t = alg U k t' from (mk_eq_mk U).2 (n'.mono_left le)) ▸ (W.lim_cl U (alg U k) h' fun _ => rfl).2)

omit [Ring B] in
private theorem tendsto_zero {f : Finset B × ℕ → ℝ} (p : ∀ i, 0 ≤ f i) (s : Finset B) (h : ∀ i, s ⊆ i.1 → f i ≤ 1 / (i.2 + 1)) : Tendsto f (atTop ×ˢ atTop) (𝓝 0) :=
  squeeze_zero' (.of_forall p) (((eventually_ge_atTop s).prod_inl _).mono h) (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd)

theorem exists_near {ε : ℝ} (p : 0 < ε) : ∃ s : Finset B, ∃ δ > (0 : ℝ), ∀ (S : Type) [Ring S] [Algebra k S] [Norm S] [Neumann S] (ρ ρ' : B →ₐ[k] S) (t t' : S),
    W.Regular ρ t → W.Regular ρ' t' → (∀ b ∈ s, ‖ρ b - ρ' b‖ ≤ δ) → ‖t - t'‖ ≤ δ → ‖W.cl ρ t - W.cl ρ' t'‖ ≤ ε := by
  by_contra! z
  choose S _ _ _ _ ρ ρ' t t' h h' n n' far using fun i : Finset B × ℕ => z i.1 (1 / (i.2 + 1)) Nat.one_div_pos_of_nat
  exact p.not_ge (ge_of_tendsto' (W.tendsto_cl_sub h h' (fun b => tendsto_zero (by simp) {b} fun i m => n i b (by simpa using m))
    (tendsto_zero (by simp) ∅ fun i _ => n' i)) fun i => (far i).le)

end GaussianCohomology.Window
