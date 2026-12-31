import GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.Main

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
open NefGradedModule Numbers Finset
universe u
variable {M : Weights} {R : Type u} [Ring R] [Length R] {e n : ℕ} {T : NefGradedModule M R} {C C' : Coefficients} {a b : M.nef} {δ : M.Vert}
  {ι : Type} [Fintype ι]

def Factor.Like (F : Factor M C) (F' : Factor M C') (z : C.X → C.T → ℝ) : Prop :=
  ∃ (p : C.X ≃ᵐ C'.X) (q : C.T ≃ C'.T) (r : Fin C.m → Fin C'.m), (∀ x, C'.colour (p x) = r (C.colour x)) ∧
    (∀ U, MeasurableSet U → F'.bump U = F.bump (p ⁻¹' U)) ∧ (∀ t, F'.curve (q t) = F.curve t) ∧ F'.base = F.base ∧ ∀ x t, z x t = C'.coef (p x) (q t)

namespace Numbers
variable {g g' : M.Vert → M.Λ → ℝ} {F : Factor M C}

def mix (c : ι → ℝ) (o : ι → M.Λ) : Module.End ℝ (M.Λ → ℝ) := ∑ i, c i • move (o i)

theorem Cocycle.sum {g : ι → M.Vert → M.Λ → ℝ} (h : ∀ i, Cocycle (g i)) (c : ι → ℝ) : Cocycle fun δ => ∑ i, c i • g i δ :=
  ⟨fun p => sum_mem fun i _ => ((h i).smul _).poly p, fun p q => by simp [(h _).add p q, sum_add_distrib],
    fun _ _ e => by simp [(h _).adds e, sum_add_distrib]⟩

theorem Cocycle.zero : Cocycle (M := M) 0 := ⟨by simp, by simp, by simp [Adds]⟩

theorem Cocycle.move (h : Cocycle g) (o) : Cocycle fun δ => move o (g δ) := by
  convert h.pull (.id M) o; ext; exact congrArg _ (add_comm ..)

theorem Cocycle.mix (h : Cocycle g) (c : ι → ℝ) (o) : Cocycle fun δ => mix c o (g δ) := by
  simpa [Numbers.mix] using Cocycle.sum (fun i => h.move (o i)) c

theorem abs_sum_sub_le (c : ι → ℝ) {x y w : ι → ℝ} {η} (h : ∀ i, |x i - y i| ≤ η * w i) : |∑ i, c i * x i - ∑ i, c i * y i| ≤ η * ∑ i, |c i| * w i := by
  grw [← sum_sub_distrib, abs_sum_le_sum_abs, mul_sum]
  exact sum_le_sum fun i _ => by grw [← mul_sub, abs_mul, h, mul_left_comm]

theorem Step.sum {g g' : ι → M.Vert → M.Λ → ℝ} (h : ∀ i, Step F (g i) (g' i)) (c : ι → ℝ) {o : ι → M.Λ} (m : ∀ i, o i ∈ M.nef) :
    ∃ W : M.Vert → M.Λ → ℝ, Adds W ∧ ∀ {η a ε v}, 0 ≤ η → Fits a ε → F.Near η ε v →
      |(∑ i, c i • move (o i) (g' i ε)) a - op F v (∑ i, c i • move (o i) (g i ε)) a| ≤ η * W ε a := by
  refine ⟨fun ε a => ∑ i, |c i| * op F 1 (g i ε) (a + o i), fun _ _ e => by ext; simp [(h _).old.adds e, mul_add, sum_add_distrib], fun p f n => ?_⟩
  have this (v f o a) : op F v (move o f) a = op F v f (a + o) := by simp [op_apply, add_right_comm a o]
  simpa [this] using abs_sum_sub_le c fun i => (h i).near p (f.add (m i)) n

theorem size_twist (ρ : State M R e) (t : T.Flat) (p : 0 ≤ δ) (w : b - a = M.wt δ) (o : M.nef) :
    ρ.size (T.quot (a + o) (b + o)) = (Size.of ρ).lengths T δ (a + o) := size_quot ρ t p (by simpa)

end Numbers

theorem Factor.sum_next (F : Factor M C) {C' : ι → Coefficients} {F' : ∀ i, Factor M (C' i)} {z : ι → C.X → C.T → ℝ} (l : ∀ i, F.Like (F' i) (z i))
    (c : ι → ℝ) {v : C.T → ℝ} (h : ∀ x t, ∑ i, c i * z i x t = v t) (ρ : State M R e) (t : T.Flat) (p : 0 ≤ δ) (w : b - a = M.wt δ) :
    ∑ i, c i * ((F' i).next ρ).size (T.quot a b) = ∑ t, v t * central (fun o => ρ.size (T.quot (a + o) (b + o))) F.base (F.curve t) := by
  have s (i) := step_next (F' i) ρ t
  have g := (Size.of ρ).cocycle t
  have m : Mild fun x (k : ι × C.T) => z k.1 x k.2 := fun ⟨i, t⟩ => by
    obtain ⟨p, q, _, -, -, -, -, e⟩ := l i
    obtain ⟨m, K, k⟩ := mild (C' i) (q t)
    simp only [e]; exact ⟨m.comp p.measurable, K, fun _ => k _⟩
  have := (Cocycle.sum (fun i => (s i).new) c).ext F F m (W := fun ε a => ∑ i, |c i| * op F 1 ((Size.of ρ).lengths T ε) a)
    (g' := fun ε => op F v ((Size.of ρ).lengths T ε)) (g.mix ..) (fun _ _ e => by ext; simp [g.adds e, mul_add, sum_add_distrib]) p ?_
  · simp only [size_twist ρ t p w, size_quot _ t p w]
    obtain o | ⟨⟨j⟩⟩ := isEmpty_or_nonempty (Fin C.m)
    · obtain rfl : δ = 0 := cut_colours F (· = 0) rfl (by simp +contextual) p fun _ => o.elim
      simp [(s _).new.adds.zero, g.adds.zero, central]
    simpa [central_eq F j, op_apply, Fintype.sum_prod_type, mul_sum, mul_assoc] using congrFun this a
  intro η o a ε x _ f ⟨U, j, n, m, u, k, y⟩ _
  have this (f) : op F v f a = ∑ i, c i * op F (z i x) f a := by simp only [op_apply, ← h x, sum_mul, mul_sum, mul_assoc]; exact sum_comm
  rw [this, Finset.sum_apply]
  refine abs_sum_sub_le c fun i => ?_
  obtain ⟨p, q, r, col, bump, curve, base, e⟩ := l i
  have d (v f) : op (F' i) v f a = op F (fun t => v (q t)) f a := by simp only [op_apply, Fintype.sum_prod_type, ← q.sum_comp, pt, curve, base]
  have := (s i).near (v := (C' i).coef (p x)) o f ⟨p.symm ⁻¹' U, r j, n, p.symm.measurable m,
    p.surjective.forall.2 fun x k => (col x).trans (congrArg r (u (by simpa using k))),
    by simpa [bump _ (p.symm.measurable m), Set.preimage_preimage],
    p.surjective.forall.2 fun x k => q.surjective.forall.2 fun t => by simpa only [e] using y x (by simpa using k) (i, t)⟩
  simp only [d, ← e] at this; exact this

end SteinbergRankThree.Bundles.Curves
