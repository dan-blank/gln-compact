import GaussianModel.Arakelov.Digits.VanishingSections

noncomputable section
namespace Arakelov.Digit.Setup
open Finset Filter Topology Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
variable {k I J : Type} [CommRing k] {d : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] (S : Setup d X)

structure Obj where
  {V : Type}
  [fintype : Fintype V]
  K : S.𝒜.Sub V
  a : X.G

attribute [instance] Obj.fintype

structure Count where
  l : Ultrafilter ℕ+
  dvd (q : ℕ+) : ∀ᶠ n : ℕ+ in l, (q : ℕ) ∣ n
  val : ℕ → (ℕ+ → S.Obj) → ℝ
  congr {r O O'} : (∀ᶠ n in l, O n = O' n) → val r O = val r O'

def Path (l : Ultrafilter ℕ+) (n : I → ℕ+) (p : ℕ+ → I) : Prop := ∀ᶠ m in l, n (p m) = m

class Small (l : Ultrafilter ℕ+) (r : ℕ) (V : ℕ+ → Type) [∀ n, Fintype (V n)] : Prop where
  out : ∃ C, ∀ᶠ n : ℕ+ in l, card (V n) ≤ C * n ^ r

namespace Small
variable {l : Ultrafilter ℕ+} {r s : ℕ} {V W : ℕ+ → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (W n)] {α : Type} [Fintype α]

theorem prod : Small l r V → Small l s W → Small l (r + s) fun n => V n × W n
  | ⟨a, p⟩, ⟨b, q⟩ => ⟨a * b, (p.and q).mono fun _ h => by rw [Fintype.card_prod, pow_add, mul_mul_mul_comm]; exact Nat.mul_le_mul h.1 h.2⟩

instance const : Small l 0 fun _ => α := ⟨card α, by simp⟩
instance instProd [h : Small l r V] : Small l r (α × V ·) := zero_add r ▸ const.prod h

instance [a : Small l r V] [b : Small l r W] : Small l r fun n => V n ⊕ W n :=
  have ⟨a, p⟩ := a.1; have ⟨b, q⟩ := b.1; ⟨a + b, (p.and q).mono fun _ h => by simpa [add_mul] using add_le_add h.1 h.2⟩

theorem of_tendsto {t : ℝ} (h : Tendsto (fun n : ℕ+ => (card (V n) / n ^ r : ℝ)) l (𝓝 t)) : Small l r V :=
  have ⟨C, lt⟩ := exists_nat_gt t; ⟨C, (h.eventually_le_const lt).mono fun n h => mod_cast (div_le_iff₀ (by have := n.pos; positivity)).1 h⟩
end Small

variable {S} {n : I → ℕ+} {U V W : I → Type} {b : X.G}

theorem Path.small {l p} (h : Path l n p) {a : I → X.G} (s : ShortDeg (n ·) a) : Small l d fun m => S.F.V (a (p m)) :=
  have ⟨C, le⟩ := S.F.card_le s
  ⟨C * 2 ^ d, h.mono fun m e => (le _).trans (by rw [mul_assoc, ← mul_pow, e]; gcongr; linarith [m.pos])⟩

variable (n b) in
structure Twist (a : I → X.G) : Prop where
  short : ShortDeg (n ·) a
  le (i) : e.degree ((n i : ℕ) • b) ≤ e.degree (a i)

variable [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]

abbrev Count.at (ν : S.Count) (r : ℕ) (p : ℕ+ → I) (K : ∀ i, S.𝒜.Sub (V i)) (a : I → X.G) : ℝ := ν.val r fun m => ⟨K (p m), a (p m)⟩

def copies {V : Type} (K : S.𝒜.Sub V) (L : Type) : S.𝒜.Sub (V × L) := fun α => ⨅ l, (K α).comap (.funLeft _ _ (·, l))

theorem mem_copies {V L : Type} {K : S.𝒜.Sub V} {α v} : v ∈ copies K L α ↔ ∀ l, (v ⟨·, l⟩) ∈ K α := Submodule.mem_iInf _

variable (S b) in
inductive Rule : Set S.Count → Prop
  | add {I : Type} {n : I → ℕ+} {V W : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [CardHasFewDigits (n ·) V] [CardHasFewDigits (n ·) W] {K : ∀ i, S.𝒜.Sub (V i)}
      {N L : ∀ i, S.𝒜.Sub (W i)} {a c f} : Onto n f K N L → Maps X n (fun i => c i - a i) f → IsBundle n K → IsBundle n N → IsBundle n L → Twist n b a → Twist n b c →
    Rule {ν | ∀ r p, Path ν.l n p → Small ν.l r (V <| p ·) → Small ν.l r (W <| p ·) →
      ν.at r p K a - ν.at r p (fun i => K i ⊓ S.𝒜.comap (f i) (N i)) a = ν.at r p L c - ν.at r p N c}
  | bot {I : Type} {n : I → ℕ+} (V : I → Type) [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] {a} : Twist n b a →
    Rule {ν | ∀ r p, Path ν.l n p → Small ν.l r (V <| p ·) → ν.at (V := V) r p (fun _ => ⊥) a = 0}
  | times {I : Type} {n : I → ℕ+} {V : I → Type} (W : I → Type) [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [CardHasFewDigits (n ·) V] [CardHasFewDigits (n ·) W] {K : ∀ i, S.𝒜.Sub (V i)} {a} :
    IsBundle n K → Twist n b a → Rule {ν | ∀ r s p t, Path ν.l n p → Small ν.l r (V <| p ·) → Tendsto (fun m : ℕ+ => (card (W (p m)) / m ^ s : ℝ)) ν.l (𝓝 t) →
      ν.at (r + s) p (fun i => copies (K i) (W i)) a = t * ν.at r p K a}
  | bounded {I : Type} {n : I → ℕ+} {V : I → Type} [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] {K : ∀ i, S.𝒜.Sub (V i)} {a} : IsBundle n K → Twist n b a →
    Rule {ν | ∃ C, ∀ r p (t : ℝ), Path ν.l n p → (∀ᶠ m : ℕ+ in ν.l, card (V (p m)) ≤ t * m ^ r) → |ν.at r p K a| ≤ C * t}

variable (S b) in
def counts : Filter S.Count := .generate {P | Rule S b P}

theorem Rule.holds {P : S.Count → Prop} (h : Rule S b {ν | P ν}) : ∀ᶠ ν in S.counts b, P ν := mem_generate_of_mem h

variable [CardHasFewDigits (n ·) U] [CardHasFewDigits (n ·) V] [CardHasFewDigits (n ·) W] {K K' : ∀ i, S.𝒜.Sub (V i)} {L : ∀ i, S.𝒜.Sub (W i)} {a c : I → X.G} {f : ∀ i, Matrix (V i) (W i) X.A}

omit base in
theorem Twist.add (h : Twist n b a) {t : I → ℕ} (s : Short (n ·) t) {g} (pos : 0 ≤ e.degree g) : Twist n b fun i => a i + t i • g :=
  ⟨h.1.add (.smul s g), fun i => (h.2 i).trans (by rw [map_add, map_nsmul]; exact le_add_of_nonneg_right (nsmul_nonneg pos _))⟩

omit base in
theorem Twist.refl : Twist n b fun i => (n i : ℕ) • b := ⟨.smul .refl b, fun _ => le_rfl⟩

theorem bundle_copies (h : IsBundle n K) : IsBundle n fun i => copies (K i) (W i) :=
  ⟨fun i α β g v deg m => by simp only [mem_copies] at m ⊢; exact eventually_all.2 fun l => h.1 i α β g _ (fun _ => deg _) (m l), fun α => have ⟨P, tidy, mem, fix⟩ := (h.2 α).proj
    (Framed.top (V := fun i => V i × W i)).retract (fun i => .funLeft _ _ Prod.swap ∘ₗ each (W i) (P i) ∘ₗ .funLeft _ _ Prod.swap) (fun _ => .id)
      ((Tidy.index fun _ => Prod.swap).comp ((tidy.each W).comp (.index fun _ => Prod.swap))) .id
      (fun i v _ => mem_copies.2 fun l => mem i (v ⟨·, l⟩)) fun i _ m => ⟨trivial, funext fun q => congrFun (fix i _ (mem_copies.1 m q.2)) q.1⟩⟩

theorem count_short (o : Onto n f K (fun _ => ⊥) L) (m : Maps X n (fun i => c i - a i) f) (hK : IsBundle n K) (hL : IsBundle n L) (ha : Twist n b a) (hc : Twist n b c)
    (ker : ∀ i α v, v ∈ K' i α ↔ v ∈ K i α ∧ S.𝒜.lin α (f i) v = 0) :
    ∀ᶠ ν in S.counts b, ∀ r p, Path ν.l n p → ∀ [Small ν.l r (V <| p ·)] [Small ν.l r (W <| p ·)], ν.at r p K a = ν.at r p K' a + ν.at r p L c := by
  obtain rfl : K' = fun i => K i ⊓ S.𝒜.ker (f i) := funext₂ fun i α => Submodule.ext (ker i α)
  filter_upwards [(Rule.add o m hK .bot hL ha hc).holds, (Rule.bot W hc).holds] with ν x y r p path s t
  linarith [x r p path s t, y r p path t]

theorem count_iso (o : Onto n f K (fun _ => ⊥) L) (m : Maps X n (fun i => c i - a i) f) (hK : IsBundle n K) (hL : IsBundle n L) (ha : Twist n b a) (hc : Twist n b c)
    (inj : ∀ i α, ∀ v ∈ K i α, S.𝒜.lin α (f i) v = 0 → v = 0) :
    ∀ᶠ ν in S.counts b, ∀ r p, Path ν.l n p → ∀ [Small ν.l r (V <| p ·)] [Small ν.l r (W <| p ·)], ν.at r p K a = ν.at r p L c := by
  filter_upwards [count_short (K' := fun _ => ⊥) o m hK hL ha hc fun i α v => ⟨by simp +contextual, fun h => inj i α v h.1 h.2⟩, (Rule.bot V ha).holds] with ν x y r p path s t
  linarith [x r p path, y r p path s]

theorem lin_index {V W : Type} [Fintype V] [DecidableEq V] (φ : W → V) (α v) : S.𝒜.lin α ((1 : Matrix V V X.A).submatrix id φ) v = v ∘ φ := by
  ext; simp [vecMul, dotProduct, Matrix.one_apply]

theorem count_equiv (φ : ∀ i, W i ≃ V i) (hK : IsBundle n K) (hL : IsBundle n L) (ha : Twist n b a) (iff : ∀ i α v, v ∘ φ i ∈ L i α ↔ v ∈ K i α) :
    ∀ᶠ ν in S.counts b, ∀ r p, Path ν.l n p → ∀ [Small ν.l r (V <| p ·)], ν.at r p K a = ν.at r p L a := by
  classical
  refine (count_iso ⟨by simp, fun i α v m => ?_, fun α => ⟨fun i => .funLeft _ _ (φ i).symm, .index _, fun i y m => ?_⟩⟩
    (Maps.one.submatrix (fun _ => id) (φ ·)).cast hK hL ha ha fun i α v _ z => ?_).mono fun ν h r p path s => @h r p path s ⟨by simpa only [Fintype.card_congr (φ _)] using s.1⟩
  · rwa [Submodule.mem_comap, lin_index, iff]
  · rw [lin_index, ← iff]; simpa [Function.comp_def]
  · exact (φ i).surjective.injective_comp_right ((lin_index ..).symm.trans z)

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

variable {K : Λ → ∀ i, S.𝒜.Sub (V i)}

end Arakelov.Digit.Setup
