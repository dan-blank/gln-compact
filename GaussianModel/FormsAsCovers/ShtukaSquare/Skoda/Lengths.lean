import GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Defs

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Volume Filter
open Grand.Variety (Consts)
open scoped Pointwise

variable {K F I : Type} [OpField K] [OpField F] [Consts K F] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {M M' N N' U W X : I → Finset F} {b c c' : I → F} {Λ : ℝ}
  {d a s s' l l' : ℕ}

theorem exists_glue {g : I → 𝔖} (a : Apt (single c) W) (a' : Apt (single (g • c)) W) : ∃ π : I → 𝔖, π • c = g • c ∧ ∀ M ≤ W, π • M = M := by
  have key {x} (a : Apt (single x) W) (i) : x i ⫫ ((↑) : W i → F) := (sep_iff.1 (a.out i)).apply ⟨x i, by simp⟩
  choose π e f using fun i => (key a i).exists_glue (g := g i) (h := 1) (by simpa using key a' i)
  exact ⟨π, funext e, fun M l => funext fun i => copy_eq fun x m => by simpa using congrFun (f i) ⟨x, l i m⟩⟩

theorem exists_power (b : I → F) (l : ℕ) (U : I → Finset F) : ∃ c, IsPower b l c ∧ Apt (single c) U :=
  let ⟨_, a⟩ := exists_separatedFamilies_smul (single fun i => standardTensorPower default l (b i)) U; ⟨_, fun _ => (isPow_tensorPower ..).smul _, by rwa [copy_single] at a⟩

theorem IsPower.induction {P : ℕ → (I → F) → Prop} (q : IsPower b l c) (zero : P 0 1)
    (succ : ∀ l c (g : I → 𝔖), P l c → Apt (single c) (single (g • b)) → P (l + 1) (c * g • b)) : P l c := by
  induction l generalizing c with
  | zero => rwa [show c = 1 from funext fun i => by have := q i; generalize c i = x at this; cases this; rfl]
  | succ l ih =>
    have (i : I) : ∃ (x : F) (g : 𝔖), IsPow (b i) l x ∧ x ⫫ g • b i ∧ c i = x * g • b i := by
      have := q i; generalize c i = x at this; cases this with | succ g p o => exact ⟨_, g, p, o, rfl⟩
    choose x g p o e using this
    exact (show x * g • b = c from (funext e).symm) ▸ succ l x g (ih p) ⟨fun i => by simpa [Volume.Sep] using o i⟩

section
variable (p : 0 < Λ)
include p

theorem beyond_nonneg : 0 ≤ beyond 𝓒 Λ M N := mul_nonneg p.le (sub_nonneg.2 (𝓒.tail_le_of_le p le_sup_right))

theorem beyond_eq_zero (h : 𝓒.StableHullLe M N) : beyond 𝓒 Λ M N = 0 := (mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.2 (h Λ p))).antisymm (beyond_nonneg p)

theorem beyond_triangle (M U N : I → Finset F) : beyond 𝓒 Λ M N ≤ beyond 𝓒 Λ M U + beyond 𝓒 Λ U N := by
  have := 𝓒.tail_submodular p (U := M ⊔ N) (V := U) (M := M ⊔ U) (N := U ⊔ N) (by order) (by order)
  unfold beyond; nlinarith

theorem beyond_unit (u : IsUnit c) : beyond 𝓒 Λ (single c * M) (single c * N) = beyond 𝓒 Λ M N := by
  obtain ⟨c', e⟩ := u.exists_left_inv
  have k (M) : 𝓒.tail (single c * M) Λ = 𝓒.tail M Λ :=
    (𝓒.tail_single_mul p ..).antisymm (by simpa only [← mul_assoc, ← map_mul, e, map_one, one_mul] using 𝓒.tail_single_mul p c' (single c * M))
  rw [beyond, ← mul_sup', k, k, beyond]

theorem Loses.of (h : IsPower b l c) (a : Apt (single c) (M ⊔ N)) : Loses 𝓒 Λ b l M N (beyond 𝓒 Λ (single c * M) N) := fun c' k a' => by
  choose g e using fun i => (h i).exists_smul (k i)
  obtain rfl : g • c = c' := funext e
  obtain ⟨π, e, f⟩ := exists_glue a a'
  rw [beyond, beyond, ← 𝓒.tail_copy p π (single c * M ⊔ N), copy_sup, copy_mul', copy_single, e, f M le_sup_left, f N le_sup_right]

theorem Loses.mono {r} (h : Loses 𝓒 Λ b l M N r) (u : IsUnit b) (m : 𝓒.StableHullLe M' M) (n : 𝓒.StableHullLe N N') : Loses 𝓒 Λ b l M' N' r := fun c' k a' => by
  obtain ⟨c, q, a⟩ := exists_power b l (M ⊔ N ⊔ (M' ⊔ N'))
  grw [of p q (separatedFamilies_sup_right.1 a).2 c' k a', beyond_triangle p _ (single c * M), beyond_unit p (Pi.isUnit_iff.2 fun i => (q i).isUnit (u.apply i)),
    beyond_eq_zero p m, beyond_triangle p _ N, beyond_eq_zero p n, h c q (separatedFamilies_sup_right.1 a).1]
  simp

theorem Loses.trans {r r'} (h : Loses 𝓒 Λ b l M U r) (k : Loses 𝓒 Λ b l' U N r') (u : IsUnit b) : Loses 𝓒 Λ b (l + l') M N (r + r') := fun x m n => by
  obtain ⟨c, q, a⟩ := exists_power b l (M ⊔ U ⊔ N)
  obtain ⟨c', q', a'⟩ := exists_power b l' (M ⊔ U ⊔ N ⊔ single c)
  have o := (separatedFamilies_sup_right.1 a').2
  grw [of p (c := c' * c) (fun i => add_comm l' l ▸ (q' i).mul (q i) (o.out i _ (by simp) _ (by simp))) (by rw [map_mul]; apt) x m n,
    beyond_triangle p _ (single c' * U), map_mul, mul_assoc, beyond_unit p (Pi.isUnit_iff.2 fun i => (q' i).isUnit (u.apply i)), h c q (by apt), k c' q' (by apt)]

end

def fresh (c : I → F) : Filter 𝔖 := .ofCountableInter {S | ∃ f : Frame, ∀ g : 𝔖, g • c ⫫ f → g ∈ S}
  (fun S n h => by
    have := n.to_subtype
    choose f k using fun s : S => h s.2
    exact (exists_frame f).imp fun _ l g a s m => k ⟨s, m⟩ g ((l.of_frame a).symm.apply _).symm)
  fun _ _ ⟨f, h⟩ l => ⟨f, fun g a => l (h g a)⟩

instance (c : I → F) : CountableInterFilter (fresh c) := countableInter_ofCountableInter ..

def Takes (𝓒 : Counter K F 𝒰) (c : I → F) (M N : I → Finset F) : Prop := ∀ᶠ g in fresh c, 𝓒.Sub (single (g • c) * M) N

theorem Takes.trans (h : Takes 𝓒 c M N) (k : 𝓒.Sub N N') : Takes 𝓒 c M N' := Eventually.mono h fun _ l => l.trans k

variable [Countable I]

instance (c : I → F) : (fresh c).NeBot := ⟨fun e => let ⟨f, h⟩ : ∅ ∈ fresh c := e ▸ mem_bot; let ⟨g, a⟩ := exists_apart_copy c f; h g a⟩

@[simp] theorem takes_one : Takes 𝓒 1 M N ↔ 𝓒.Sub M N := by simp [Takes]

namespace Graded
variable (𝓦 : Graded 𝓒)

section
omit [Countable I]

theorem mono (l : s ≤ s') : 𝓒.Sub (𝓦.W s) (𝓦.W s') := by
  simpa [l] using 𝓦.mul (.refl (𝓦.W s)) (𝓦.one (s' - s)) Apt.one.symm

theorem _root_.FormsAsCovers.Blur.Skoda.Polar.zero (𝓦 : Polar 𝓒 d) : 𝓒.HasMult 1 0 := fun Λ p => by
  have k := 𝓦.mult 0 Λ p
  simp [𝓦.dim, p.le, p.ne'] at k ⊢
  exact (((𝓦.one 0).le.tail_le p).trans_eq k).antisymm (𝓒.tail_nonneg p _)

theorem le_copy (g : I → 𝔖) (s) : 𝓒.Sub (𝓦.W s) (g • 𝓦.W s) := by simpa using (𝓦.copy g⁻¹ s).copy g

variable {𝓦}

theorem sub_power (h : 𝓒.Sub (single b) (𝓦.W a)) (q : IsPower b l c) : 𝓒.Sub (single c) (𝓦.W (l * a)) :=
  q.induction (P := fun l c => 𝓒.Sub (single c) (𝓦.W (l * a))) (𝓦.one _) fun l c g k o => by
    rw [map_mul, Nat.succ_mul]; exact 𝓦.mul k ((copy_single g b ▸ h.copy g).trans (𝓦.copy _ _)) o

end

variable {𝓦}

end Graded

namespace Filtration
variable {𝓦 : Graded 𝓒} (𝔞 : Filtration 𝓦)

omit [Countable I] in
theorem mono {j j' t t'} (l : j' ≤ j) (k : j + t ≤ j' + t') : 𝓒.Sub (𝔞.X j t) (𝔞.X j' t') := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show t + i ≤ t' by omega)
  simpa using 𝔞.mul (𝔞.anti j' i t) ((𝓦.one s).trans (𝔞.zero s)) Apt.one.symm

end Filtration
end FormsAsCovers.Blur.Skoda
