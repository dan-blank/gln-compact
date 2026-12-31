import ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts
variable {F σ σ' P : Type} [Field F]

def InZariskiClosure (S : Set (σ → F)) (x : σ → F) : Prop := ∀ f : MvPolynomial σ F, (∀ y ∈ S, f.eval y = 0) → f.eval x = 0

def near (x : σ → F) : Filter (σ → F) where
  sets := {S | ∃ q : MvPolynomial σ F, q.eval x ≠ 0 ∧ ∀ y, q.eval y ≠ 0 → y ∈ S}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset := fun ⟨q, h, h'⟩ hs => ⟨q, h, fun y hy => hs (h' y hy)⟩
  inter_sets := fun ⟨q, h, h'⟩ ⟨q', k, k'⟩ => ⟨q * q', by simp [h, k], fun y hy => by
    rw [map_mul, mul_ne_zero_iff] at hy; exact ⟨h' y hy.1, k' y hy.2⟩⟩

variable {x : σ → F}

theorem self_of_near {Q : (σ → F) → Prop} (h : ∀ᶠ y in near x, Q y) : Q x := h.elim fun _ h => h.2 x h.1

theorem InZariskiClosure.exists {S : Set (σ → F)} (hS : InZariskiClosure S x) {Q : (σ → F) → Prop} (h : ∀ᶠ y in near x, Q y) : ∃ y ∈ S, Q y := by
  obtain ⟨q, h, h'⟩ := h
  by_contra! H
  exact h (hS q fun y hy => by_contra fun hq => H y hy (h' y hq))

def reg (x : σ → F) : Subalgebra F ((σ → F) → F) where
  carrier := {f | ∃ a q : MvPolynomial σ F, ∀ᶠ y in near x, q.eval y ≠ 0 ∧ f y = a.eval y / q.eval y}
  mul_mem' := fun ⟨a, q, h⟩ ⟨a', q', h'⟩ => ⟨a * a', q * q', by
    filter_upwards [h, h'] with y h h'; simp [h, h', div_mul_div_comm]⟩
  add_mem' := fun ⟨a, q, h⟩ ⟨a', q', h'⟩ => ⟨a * q' + q * a', q * q', by
    filter_upwards [h, h'] with y h h'; simp [h, h', div_add_div]⟩
  algebraMap_mem' := fun r => ⟨.C r, 1, by simp⟩

theorem reg_inv {f : (σ → F) → F} (h : f ∈ reg x) (h0 : f x ≠ 0) : f⁻¹ ∈ reg x ∧ ∀ᶠ y in near x, f y ≠ 0 := by
  obtain ⟨a, q, h⟩ := h
  have ha : ∀ᶠ y in near x, a.eval y ≠ 0 := ⟨a, fun e => h0 (by simp [(self_of_near h).2, e]), fun _ h => h⟩
  refine ⟨⟨q, a, ?_⟩, ?_⟩ <;> filter_upwards [h, ha] with y h ha <;> simp [h, ha]

theorem InZariskiClosure.map {S : Set (σ → F)} {S' : Set (σ' → F)} (hS : InZariskiClosure S x) (φ : (σ → F) → σ' → F) (hφ : ∀ s, (φ · s) ∈ reg x)
    (h : ∀ᶠ y in near x, y ∈ S → φ y ∈ S') : InZariskiClosure S' (φ x) := fun f hf => by
  have : (fun y => f.eval (φ y)) ∈ reg x := by
    clear hf
    induction f using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.eval_C]; exact (reg x).algebraMap_mem a
    | add f g hf hg => simp only [map_add]; exact add_mem hf hg
    | mul_X f s hf => simp only [map_mul, MvPolynomial.eval_X]; exact mul_mem hf (hφ s)
  by_contra h0
  obtain ⟨y, h1, h2, h3⟩ := hS.exists (h.and (reg_inv this h0).2)
  exact h3 (hf _ (h2 h1))

variable {M N : (σ → F) → Matrix P P F}

variable [Fintype P] [DecidableEq P]

def SatisfiesResolventIdentity (G T G' : Matrix P P F) : Prop := G' + G' * T * G = G

variable {G T G' : Matrix P P F}

theorem SatisfiesResolventIdentity.mul (h : SatisfiesResolventIdentity G T G') : (1 - T * G') * (1 + T * G) = 1 := by
  unfold SatisfiesResolventIdentity at h; linear_combination (norm := noncomm_ring) -(T * h)

theorem sl_iff : SatisfiesResolventIdentity G T G' ↔ (1 + T * G).det ≠ 0 ∧ G * (1 + T * G)⁻¹ = G' := by
  have e : SatisfiesResolventIdentity G T G' ↔ G' * (1 + T * G) = G := by simp [SatisfiesResolventIdentity, mul_add, mul_assoc]
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => e.2 (h' ▸ nonsing_inv_mul_cancel_right _ _ h.isUnit)⟩
  have hu := isUnit_det_of_left_inverse h.mul
  exact ⟨hu.ne_zero, by rw [← mul_nonsing_inv_cancel_right _ G' hu, e.1 h]⟩

theorem SatisfiesResolventIdentity.trans {T' G'' : Matrix P P F} (h : SatisfiesResolventIdentity G T G') (h' : SatisfiesResolventIdentity G' T' G'') : SatisfiesResolventIdentity G (T + T') G'' := by
  unfold SatisfiesResolventIdentity at *; linear_combination (norm := noncomm_ring) h' * (1 + T * G) + (1 - G'' * T') * h

def pairOfEntryList (y : Bool × P × P → F) : Pair P F := fun e => of fun a b => y (e, a, b)

structure IsLim (c : P → P) (Lim : Set P → Pair P F → Prop) : Prop where
  congr : ∀ {X H H'}, Lim X H → (∀ e, ∀ a ∈ X, ∀ b ∈ X, H e a b = H' e a b) → Lim X H'
  closed : ∀ {X H}, InZariskiClosure {y | Lim X (pairOfEntryList y)} (ents H) → Lim X H
  slope : ∀ {X X' H H'} (t : P → F), Lim X H → X' ⊆ X → (∀ a, t (c a) = -t a) → (∀ a ∉ X, t a = 0) → (∀ a ∈ X', t a = 0) →
    (∀ e, SatisfiesResolventIdentity (H e) (diagonal t) (H' e)) → Lim X' H'

theorem IsLim.mono {c : P → P} {Lim : Set P → Pair P F → Prop} (S : IsLim c Lim) {X X' H} (h : Lim X H) (le : X' ⊆ X) : Lim X' H :=
  S.slope 0 h le (by simp) (by simp) (by simp) (by simp [SatisfiesResolventIdentity])

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem sl_diag {t : P → F} : SatisfiesResolventIdentity G (diagonal t) G' ↔ ∀ a b, G' a b + ∑ k, G' a k * t k * G k b = G a b := by
  simp only [SatisfiesResolventIdentity, ← Matrix.ext_iff, Matrix.add_apply, mul_apply (M := G' * diagonal t), mul_diagonal]

theorem SatisfiesResolventIdentity.submatrix {t : P → F} (h : SatisfiesResolventIdentity G (diagonal t) G') {f : Q → P} (hf : Function.Injective f) (ht : ∀ a ∉ Set.range f, t a = 0) :
    SatisfiesResolventIdentity (G.submatrix f f) (diagonal (t ∘ f)) (G'.submatrix f f) := sl_diag.2 fun a b =>
  .trans (congrArg (G' (f a) (f b) + ·) (Fintype.sum_of_injective f hf _ _ (fun k hk => by simp [ht k hk]) fun _ => rfl))
    (sl_diag.1 h (f a) (f b))

end ArtinSoluble.G.LayerInduction
