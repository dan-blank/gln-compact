import GaussianModel.FormsAsCovers.MainTheorem.Diagonal.KernelUpperBound

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open Filter QuaternionForms Submodule Diagonal Diagonal.Pairing
open Grand.Limit (Divisors IsConvex)
open scoped ENNReal

section
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (G : Gauge R) {K F Γ Γ' Z N W : Submodule R M} {c π σ τ : Module.End R M}

theorem gauge_square (σ : Module.End R M) (U V : Submodule R M) : G (U ⊓ V.comap σ) ⊥ + G (U.map σ ⊔ V) ⊥ = G U ⊥ + G V ⊥ := by
  rw [← G.add_of_le (le_sup_right : V ≤ U.map σ ⊔ V) bot_le, G.sup_self, ← G.map_add_comap (f := σ) (Y' := V) bot_le U]; ring

theorem gauge_le_of_le {ε} (l : Z ≤ F) (fin : G Z ⊥ ≠ ∞) (h : G F ⊥ ≤ G Z ⊥ + ε) : G F Z ≤ ε :=
  ENNReal.le_of_add_le_add_right fin ((G.add_of_le l bot_le).trans_le (h.trans_eq (add_comm ..)))

end

variable {P I : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {B : Diagonal.Base X} {c : (P → ℝ) → ℝ → B.cone} {S : Pairing X} {D : P → ℝ} {ε δ : ℝ≥0∞}

section
variable (𝓢 : S.Scene c) {U V : Submodule 𝓢.R 𝓢.N} {σ : Module.End 𝓢.R 𝓢.N} {τ : Module.End 𝓢.R 𝓢.T.A}

structure Over (σ : Module.End 𝓢.R 𝓢.N) (τ : Module.End 𝓢.R 𝓢.T.A) : Prop where
  comm (φ : S.Φ) (v : 𝓢.N) : σ (φ • v) = φ • σ v
  mul (u : S.U) (v : 𝓢.N) : τ (𝓢.T.mul u v) = 𝓢.T.mul u (σ v)

variable (D ε) in
structure IsNearlyExactOn (U : Submodule 𝓢.R 𝓢.N) : Prop where
  full : S.IsFull U
  finite : 𝓢.G (𝓢.row D U) ⊥ ≠ ∞
  le : 𝓢.G (𝓢.row D U) ⊥ ≤ Rk (S.gen D) ⊥ * 𝓢.G U ⊥ + ε

theorem exists_over (comm : ∀ (φ : S.Φ) v, σ (φ • v) = φ • σ v) : ∃ τ, Over 𝓢 σ τ := (𝓢.flat.lift σ comm).imp fun _ => .mk comm

theorem prod_sup (L) : 𝓢.T.prod L (U ⊔ V) = 𝓢.T.prod L U ⊔ 𝓢.T.prod L V :=
  le_antisymm (𝓢.T.prod_le.2 fun u m _ k => let ⟨_, a, _, b, e⟩ := mem_sup.1 k; by rw [← e, map_add]; exact add_mem_sup (𝓢.T.mul_mem m a) (𝓢.T.mul_mem m b))
    (sup_le (𝓢.T.prod_mono le_rfl le_sup_left) (𝓢.T.prod_mono le_rfl le_sup_right))

variable {𝓢}

theorem full_sup (a : S.IsFull U) (b : S.IsFull V) : S.IsFull (U ⊔ V) := fun c m _ k =>
  let ⟨_, x, _, y, e⟩ := mem_sup.1 k; by rw [← e, smul_add]; exact add_mem_sup (a c m _ x) (b c m _ y)

theorem Over.map (h : Over 𝓢 σ τ) (L U) : (𝓢.T.prod L U).map τ = 𝓢.T.prod L (U.map σ) :=
  le_antisymm (map_le_iff_le_comap.2 (𝓢.T.prod_le.2 fun u m v k => mem_comap.2 (h.mul u v ▸ 𝓢.T.mul_mem m (mem_map_of_mem k))))
    (𝓢.T.prod_le.2 fun u m _ ⟨v, k, e⟩ => ⟨_, 𝓢.T.mul_mem m k, e ▸ h.mul u v⟩)

theorem Over.full (h : Over 𝓢 σ τ) (a : S.IsFull U) : S.IsFull (U.map σ) := fun c m _ ⟨v, k, e⟩ => ⟨_, a c m v k, e ▸ h.comm c v⟩

theorem le_row (h : S.IsFull U) : Rk (S.gen D) ⊥ * 𝓢.G U ⊥ ≤ 𝓢.G (𝓢.row D U) ⊥ := by simpa [Pairing.gen] using 𝓢.le_row (S.lat D) h

theorem IsNearlyExactOn.mono (h : IsNearlyExactOn D ε 𝓢 U) (l : ε ≤ δ) : IsNearlyExactOn D δ 𝓢 U := ⟨h.1, h.2, h.3.trans (add_le_add_right l _)⟩

theorem IsNearlyExactOn.row_le (a : IsNearlyExactOn D ε 𝓢 U) (b : S.IsFull V) : 𝓢.G (𝓢.row D U) (𝓢.row D V) ≤ Rk (S.gen D) ⊥ * 𝓢.G U V + ε := by
  have le : 𝓢.row D (U ⊓ V) ≤ 𝓢.row D U := 𝓢.T.prod_mono le_rfl inf_le_left
  refine (𝓢.G.anti_right (𝓢.T.prod_mono le_rfl inf_le_right)).trans (gauge_le_of_le _ le (ne_top_of_le_ne_top a.finite (𝓢.G.mono_left le)) (a.le.trans ?_))
  refine le_trans ?_ (add_le_add_left (le_row (U := U ⊓ V) fun c m v k => ⟨a.full c m v k.1, b c m v k.2⟩) _)
  rw [← 𝓢.G.add_of_le (inf_le_left : U ⊓ V ≤ U) bot_le, 𝓢.G.self_inf, mul_add, add_comm (_ * _), add_assoc]

theorem IsNearlyExactOn.square (a : IsNearlyExactOn D ε 𝓢 U) (b : IsNearlyExactOn D δ 𝓢 V) (h : Over 𝓢 σ τ) :
    IsNearlyExactOn D (ε + δ) 𝓢 (U ⊓ V.comap σ) ∧ IsNearlyExactOn D (ε + δ) 𝓢 (U.map σ ⊔ V) ∧ 𝓢.G (𝓢.row D U ⊓ (𝓢.row D V).comap τ) (𝓢.row D (U ⊓ V.comap σ)) ≤ ε + δ := by
  have meet : S.IsFull (U ⊓ V.comap σ) := fun c m v k => ⟨a.full c m v k.1, mem_comap.2 (h.comm c v ▸ b.full c m _ k.2)⟩
  have join := full_sup (h.full a.full) b.full
  have le : 𝓢.row D (U ⊓ V.comap σ) ≤ 𝓢.row D U ⊓ (𝓢.row D V).comap τ := le_inf (𝓢.T.prod_mono le_rfl inf_le_left)
    (map_le_iff_le_comap.1 ((h.map ..).trans_le (𝓢.T.prod_mono le_rfl (map_le_iff_le_comap.2 inf_le_right))))
  have sum := gauge_square 𝓢.G τ (𝓢.row D U) (𝓢.row D V)
  rw [h.map, ← prod_sup] at sum
  have fin := ENNReal.add_ne_top.1 (sum.trans_ne (ENNReal.add_ne_top.2 ⟨a.finite, b.finite⟩))
  have less := ne_top_of_le_ne_top fin.1 (𝓢.G.mono_left le)
  replace sum := sum.trans_le (add_le_add a.le b.le)
  rw [add_add_add_comm, ← mul_add, ← gauge_square 𝓢.G σ U V, mul_add] at sum
  have x := le_row (D := D) meet; have y := le_row (D := D) join
  have key := ENNReal.le_of_add_le_add_right fin.2 ((sum.trans_eq (add_right_comm ..)).trans (add_le_add_right y _))
  exact ⟨⟨meet, less, (𝓢.G.mono_left le).trans key⟩, ⟨join, fin.2, ENNReal.le_of_add_le_add_left fin.1 ((sum.trans_eq (add_assoc ..)).trans (add_le_add_left (x.trans (𝓢.G.mono_left le)) _))⟩,
    gauge_le_of_le _ le less (key.trans (add_le_add_left x _))⟩

end

variable {l : Filter I} {𝓢 : I → S.Scene c} {U V : ∀ i, Submodule (𝓢 i).R (𝓢 i).N} {σ : ∀ i, Module.End (𝓢 i).R (𝓢 i).N}

variable (l 𝓢 U) in
def HasGenericLengths : Prop := ∀ ⦃D⦄, IsConvex D → ∀ ⦃ε⦄, 0 < ε → ∀ᶠ i in l, IsNearlyExactOn D ε (𝓢 i) (U i)

theorem HasGenericLengths.of (free : S.IsFree) (h : Pairing.IsDeep l U) : HasGenericLengths l 𝓢 U := fun _ cv _ pos =>
  ((h.finite free cv).and (Below.iff.1 (h.below free cv) _ pos)).mono fun i k => ⟨h.full i, k.1, k.2⟩

theorem HasGenericLengths.inf (a : HasGenericLengths l 𝓢 U) (b : HasGenericLengths l 𝓢 V) (comm : ∀ i (φ : S.Φ) v, σ i (φ • v) = φ • σ i v) : HasGenericLengths l 𝓢 fun i => U i ⊓ (V i).comap (σ i) := fun _ cv ε pos =>
  have half := ENNReal.half_pos pos.ne'
  ((a cv half).and (b cv half)).mono fun i k => (exists_over _ (comm i)).elim fun _ h => (k.1.square k.2 h).1.mono (ENNReal.add_halves ε).le

end FormsAsCovers.Summit.Far.Wide
