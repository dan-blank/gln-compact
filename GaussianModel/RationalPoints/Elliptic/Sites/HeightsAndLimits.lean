import GaussianModel.RationalPoints.Elliptic.Sites.Independence
import GaussianModel.RationalPoints.Scalars.ExtensionsAndLimits

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Variety Filter Topology
variable {k : Type} [Field k] {ι σ X I : Type} [Finite ι] [Variety k X]

theorem LPoint.exists_of_rel [Ground k] {T : Type*} {L : T → Lin} {L' : Lin} [∀ n, Module k (L n).M] [∀ n, Linear k (L n)] [Module k L'.M] [Linear k L']
    (P : ∀ n, LPoint X (L n)) (R : ∀ {ι : Type} [Finite ι], (∀ n, (L n).Sub ι) → L'.Sub ι → Prop) {W : L'.Sub Unit} {A : Idx X → L'.Sub (Fin 4)}
    (unique : ∀ {ι : Type} [Finite ι] {U} {V V' : L'.Sub ι}, R U V → R U V' → V = V') (bot : ∀ (ι : Type) [Finite ι], R (ι := ι) (fun _ => ⊥) ⊥)
    (inter : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {U V U' V'}, R U V → R U' V' → R (fun n => U n ⊓ (U' n).scalarComap f) (V ⊓ V'.scalarComap f))
    (image : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {U V}, R U V → R (fun n => (U n).scalarMap₂ f) (V.scalarMap₂ f))
    (base : ∀ (ι : Type) [Finite ι], R (fun n => (P n).base.pow ι) (W.pow ι)) (l : ∀ j, R (fun n => (P n).lines j) (A j))
    (h : ∀ {ι : Type} [Finite ι] (Φ : Formula k ι (Idx X)), R (fun n => Φ.eval (P n).base (P n).lines) (Φ.eval W A)) :
    ∃ Q : LPoint X L', Q.base = W ∧ ∀ j, Q.lines j = A j := by
  have r {ι : Type} [Finite ι] (E : X → Submodule k (ι → k)) : R (P · E) ((formula E).eval W A) := by simpa only [← eq_eval] using h (formula E)
  refine ⟨⟨W, fun E => (formula E).eval W A, fun n => unique (r _) ?_, unique (r _) ?_, fun f E _ F a b c e => unique (r _) ?_,
    fun f E _ a b e => unique (r _) ?_⟩, rfl, fun j => unique (r _) (l j)⟩
  · simpa only [(P _).junk n] using bot _
  · intros; simpa only [top] using base _
  · simpa only [(P _).inter f a b c e] using inter f (r E) (r F)
  · simpa only [(P _).image f a b e] using image f (r E)

section
variable {L : Lin} [Module k L.M] [Linear k L] [Ranked L]

namespace Formula
variable (Φ : Formula k ι σ) {A B : σ → L.Sub (Fin 4)} {c : ℝ}

theorem ht_le [Degrees L] [(Neutral : Class L).HasScalars k] (b : ∀ j, Bdl (A j)) (h : ∀ j, ht (A j) ≤ c) : ht (Φ.eval ⊤ A) ≤ Nat.card Φ.β * c := by
  have := Fintype.ofFinite Φ.β
  rw [eval, inf_eq_right.2 (by simp)]
  grw [ht_scalarMap_le _ (by in_class), ht_kcomap_le _ (by in_class), ht_pi fun _ => b _, h]; simp

theorem tendsto {T : Type*} {l : Filter T} {W : T → L.Sub Unit} {A : T → σ → L.Sub (Fin 4)} {W'} (w : Tendsto W l (𝓝 W'))
    (h : ∀ j, Tendsto (A · j) l (𝓝 (B j))) : Tendsto (fun n => Φ.eval (W n) (A n)) l (𝓝 (Φ.eval W' B)) := by
  have c : Continuous fun p : L.Sub Unit × (σ → L.Sub (Fin 4)) => Φ.eval p.1 p.2 := by unfold eval; fun_prop
  simpa only [Function.comp_def] using (c.tendsto (W', B)).comp (w.prodMk_nhds (tendsto_pi_nhds.2 h))

end Formula

variable [Ground k]

namespace Point

theorem tendsto {T : Type*} {l : Filter T} {P : T → Point k L} {Q : Point k L} (h : Tendsto (P · line) l (𝓝 (Q line)))
    (E : M k → Submodule k (ι → k)) : Tendsto (P · E) l (𝓝 (Q E)) := by
  simpa only [← eq_eval] using (formula E).tendsto (tendsto_const_nhds (x := ⊤)) fun _ => h

variable [Degrees L] [(Neutral : Class L).HasScalars k]

theorem Joint.ht_pi_le [Fintype σ] {P : σ → Point k L} (h : Joint P) (b : ∀ j, Bdl (P j line)) (E : (σ → M k) → Submodule k (ι → k)) :
    ht (pi P E) ≤ Nat.card (formula E).β * ∑ j, ht (P j line) :=
  h.pi_eq_eval E ▸ (formula E).ht_le b fun j => Finset.single_le_sum (fun j _ => Degrees.ht_nonneg (b j)) (Finset.mem_univ j)

theorem ht_le {P : Point k L} (b : Bdl (P line)) (E : M k → Submodule k (ι → k)) : ht (P E) ≤ Nat.card (formula E).β * ht (P line) :=
  P.eq_eval E ▸ (formula E).ht_le (fun _ => b) fun _ => le_rfl

variable {K : Class L} [K.HasScalars k] {P Q : Point k L}

omit [(Neutral : Class L).HasScalars k] in
theorem over_iff : P.Over K ↔ K (P line) ∧ Bdl (P line) := ⟨fun h => ⟨h.mem _, h.bdl⟩, fun h => ⟨mem h.1, h.2⟩⟩

theorem Over.smul {A : Type} [SMul A (M k)] (h : P.Over K) (a : A) : (a • P).Over K := ⟨fun _ => smul_mem a (h.mem _), smul_mem a h.bdl⟩
theorem over_zero : (0 : Point k L).Over K := ⟨fun _ => zero_mem, zero_mem⟩
theorem Over.add (p : P.Over K) (q : Q.Over K) (h : Joint ![P, Q]) : (P + Q).Over K := ⟨fun _ => h.add_mem (p.mem _) (q.mem _), h.add_mem p.bdl q.bdl⟩
theorem Joint.comb_over [Fintype σ] {P : σ → Point k L} (h : Joint P) (o : ∀ j, (P j).Over K) (a) : (comb a P).Over K :=
  ⟨fun _ => h.comb_mem (fun j => (o j).mem _) a, h.comb_mem (fun j => (o j).bdl) a⟩

end Point
end

variable {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} {L' : Lin} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] [Ranked L'] [Degrees L']
  [∀ n, Module k (L n).M] [∀ n, Linear k (L n)] [Module k L'.M] [Linear k L'] {Λ : Limit 𝒰 L c L'} [Λ.KeepsScalars k]

theorem Formula.to_eval (Φ : Formula k ι σ) {W W'} {A : ∀ n, σ → (L n).Sub (Fin 4)} {B} (w : Λ.To W W') (h : ∀ j, Λ.To (A · j) (B j)) :
    Λ.To (fun n => Φ.eval (W n) (A n)) (Φ.eval W' B) := ((w.pow _).inf ((Limit.To.pi fun _ => h _).limit_scalarComap _)).limit_scalarMap _

variable [Ground k]

namespace LPoint
variable {P : ∀ n, LPoint X (L n)} {Q : LPoint X L'}

theorem to_apply (w : Λ.To (fun n => (P n).base) Q.base) (h : ∀ j, Λ.To (fun n => (P n).lines j) (Q.lines j)) (E : X → Submodule k (ι → k)) :
    Λ.To (P · E) (Q E) := by simpa only [← eq_eval] using (formula E).to_eval w h

variable (P) in
theorem exists_to {W} {A : Idx X → L'.Sub (Fin 4)} (w : Λ.To (fun n => (P n).base) W) (h : ∀ j, Λ.To (fun n => (P n).lines j) (A j)) :
    ∃ Q : LPoint X L', Q.base = W ∧ ∀ j, Q.lines j = A j :=
  exists_of_rel P (fun U V => Λ.To U V) Limit.To.unique (fun _ _ => Λ.to_bot) (fun f _ _ _ _ a b => a.inf (b.limit_scalarComap f)) (fun f _ _ a => a.limit_scalarMap f)
    (fun ι _ => w.pow ι) h fun Φ => Φ.to_eval w h

end LPoint

namespace Point
variable {P Q : ∀ n, Point k (L n)} {P' Q' : Point k L'}

theorem exists_to {A} (h : Λ.To (P · line) A) : ∃ P' : Point k L', P' line = A := by
  obtain ⟨Q, b, l⟩ := LPoint.exists_to (fun n => (P n).toL) Λ.to_top fun _ => h
  have : Q.Full := ⟨b⟩
  exact ⟨Q.toPoint, l ()⟩

variable (Λ P) in
def lim : Point k L' := ofLine k (Λ.lim (P · line))

theorem to_apply (h : Λ.To (P · line) (P' line)) (E : M k → Submodule k (ι → k)) : Λ.To (P · E) (P' E) :=
  LPoint.to_apply (P := fun n => (P n).toL) (Q := P'.toL) Λ.to_top (fun _ => h) E

end Point
end GaussianFoundations.Points
