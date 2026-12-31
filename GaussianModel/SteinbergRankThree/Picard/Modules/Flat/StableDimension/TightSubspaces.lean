import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.DimensionLemmas
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.Negligible

namespace SteinbergRankThree.Hodge

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {ι β α : Type} [Finite ι] [Finite β] [Fintype α] {κ ω : ℕ → ℝ}
  {N A M M' S T : ℕ → Ω.Sub ι} {P B K D : ℕ → Ω.Sub β} {Y : ℕ → Sys Ω} {f : ℕ → Ω.Map ι β}

variable (V) in
structure Inside (S N : ℕ → Ω.Sub ι) : Prop where
  const (n) : V.const (S n)
  le (n) : S n ≤ N n

variable (V) in
structure Carries (f : ℕ → Ω.Map ι β) (N A : ℕ → Ω.Sub ι) (P B : ℕ → Ω.Sub β) : Prop where
  const (n) : V.const.toClass.HasMap (f n)
  source (n) : (f n).image (N n) ≤ P n
  kernel (n) : (f n).image (A n) ≤ B n

namespace Inside

theorem bot : Inside V ⊥ N := ⟨fun _ => Class.bot _, fun _ => bot_le⟩

variable (s : Inside V S N)
include s

theorem trans (l : N ≤ T) : Inside V S T := ⟨s.const, fun n => (s.le n).trans (l n)⟩

theorem sup (t : Inside V T N) : Inside V (S ⊔ T) N := ⟨fun n => Class.sup _ (s.const n) (t.const n), fun n => sup_le (s.le n) (t.le n)⟩

theorem inf (t : ∀ n, V.const (T n)) : Inside V (S ⊓ T) N := ⟨fun n => Class.inf _ (s.const n) (t n), fun n => inf_le_left.trans (s.le n)⟩

theorem prod (d : Inside V D P) : Inside V (fun n => (S n).prod (D n)) fun n => (N n).prod (P n) :=
  ⟨fun n => Class.prod _ (s.const n) (d.const n), fun n => Lin.Sub.prod_mono (s.le n) (d.le n)⟩

theorem image (c : Carries V f N A P B) : Inside V (fun n => (f n).image (S n)) P :=
  ⟨fun n => (c.const n).image (s.const n), fun n => ((f n).image_mono (s.le n)).trans (c.source n)⟩

end Inside

theorem Inside.pi {S N : α → ℕ → Ω.Sub ι} (s : ∀ a, Inside V (S a) (N a)) : Inside V (fun n => .pi (S · n)) fun n => .pi (N · n) :=
  ⟨fun n => Class.pi _ fun a => (s a).const n, fun n => Lin.Sub.pi_mono fun a => (s a).le n⟩

theorem Carries.fst : Carries V (fun _ => .ofMat .fst) (fun n => (N n).prod (P n)) (fun n => (A n).prod (B n)) N A := ⟨by simp, by simp, by simp⟩

theorem Carries.snd : Carries V (fun _ => .ofMat .snd) (fun n => (N n).prod (P n)) (fun n => (A n).prod (B n)) P B := ⟨by simp, by simp, by simp⟩

theorem Carries.graph (c : Carries V f N A P B) : Carries V (fun n => .pair 1 (f n)) N A (fun n => (N n).prod (P n)) fun n => (A n).prod (B n) :=
  have h {f : Ω.Map ι β} {N P} (l : f.image N ≤ P) : (Lin.Map.pair 1 f).image N ≤ N.prod P :=
    Lin.Map.image_le_iff.2 fun x m => by simpa [m] using Lin.Map.image_le_iff.1 l m
  ⟨fun n => .pair .one (c.const n), fun n => h (c.source n), fun n => h (c.kernel n)⟩

theorem excess_image_eq₄ (f : Ω.Map ι β) (X Y) : exc (f.image X) Y = exc X (f.preimage Y) := by
  have a := f.rk_exact X; have b := f.rk_exact (X ⊓ f.preimage Y)
  rw [inf_assoc, inf_eq_right.2 (f.preimage_mono bot_le), f.image_inf_preimage] at b
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith

namespace Family

variable (𝓕 κ ω N A M) in
structure IsTightRealisation : Prop extends 𝓕.Tempered κ N A where
  weight : ∀ᶠ n in 𝓕.𝒰, 0 < (ω * κ) n
  constant (n) : V.const (M n)
  small : 𝓕.Little κ fun n => exc (N n ⊓ M n) (A n)
  exc_le {S : ℕ → Ω.Sub ι} : Inside V S N → 𝓕.Little (ω * κ) fun n => exc (S n) (M n) - 𝓕.dimOf κ S A * (ω n * κ n)

variable [Complete Ω]

namespace Tempered

variable (t : 𝓕.Tempered κ N A)
include t

theorem part (s : Inside V S N) : 𝓕.Tempered κ S A := t.mono s.const s.le

variable (y : 𝓕.Mild Y)
include y

theorem dimOf_small (s : Inside V S N) (z : 𝓕.Little κ fun n => exc (S n) (A n)) : 𝓕.dimOf κ S A Y = 0 := by
  have b := t.part .bot
  have := b.dimOf_chain y (f := fun _ => 1) (fun _ => Class.HasMap.one) t.kernel (by simp)
  simp only [Pi.bot_apply, bot_inf_eq, Lin.Map.image_bot] at this
  rw [← bot_sup_eq S, b.dimOf_sup_null y s.const z]
  exact le_antisymm (by simpa [Pi.bot_def] using this) (b.dimOf_nonneg y.over)

variable (t' : 𝓕.Tempered κ P B) (c : Carries V f N A P B) (s : Inside V S N) (i : Inside V T S)
include t' c s i

theorem dimOf_image_sup_le (d : Inside V D P) : 𝓕.dimOf κ ((fun n => (f n).image (S n)) ⊔ D) B Y + 𝓕.dimOf κ T A Y ≤
    𝓕.dimOf κ S A Y + 𝓕.dimOf κ ((fun n => (f n).image (T n)) ⊔ D) B Y :=
  have w := ((i.trans s.le).image c).sup d
  le_trans (add_le_add_left ((t'.part ((s.image c).sup w)).dimOf_mono y ((s.image c).sup d).const (sup_le_sup_left le_sup_right _)) _) <|
    (t.part s).dimOf_image_sup y (t'.part w) c.const (fun n => ((f n).image_mono inf_le_right).trans (c.kernel n)) i.const i.le fun _ => le_sup_left

theorem dimOf_image_add_le (z : 𝓕.Little κ fun n => exc ((f n).image (T n)) (B n)) :
    𝓕.dimOf κ (fun n => (f n).image (S n)) B Y + 𝓕.dimOf κ T A Y ≤ 𝓕.dimOf κ S A Y := by
  simpa [t'.dimOf_small y ((i.trans s.le).image c) z] using t.dimOf_image_sup_le y t' c s i .bot

end Tempered

variable (𝓕 κ ω N A M) in
def Lowers : Prop := (∀ n, V.const (M n)) ∧
  ∀ S, Inside V S N → 𝓕.Little (ω * κ) fun n => exc (S n) (M n) - (𝓕.dimOf κ S A - 𝓕.dimOf κ (S ⊓ M) A) * (ω n * κ n)

theorem Lowers.inf (h : 𝓕.Lowers κ ω N A M) (k : 𝓕.Lowers κ ω N A M') : 𝓕.Lowers κ ω N A (M ⊓ M') :=
  ⟨fun n => Class.inf _ (h.1 n) (k.1 n), fun S s => ((h.2 S s).add (k.2 _ (s.inf h.1))).mono fun n => by
    simp only [Pi.inf_apply, excess_inf_eq_add₂, inf_assoc]; linarith⟩

theorem Lowers.realm (h : 𝓕.Lowers κ ω N A M) (t : 𝓕.Tempered κ N A) (p : ∀ᶠ n in 𝓕.𝒰, 0 < (ω * κ) n)
    (z : 𝓕.Little κ fun n => exc (N n ⊓ M n) (A n)) : 𝓕.IsTightRealisation κ ω N A M :=
  ⟨t, p, h.1, z, fun s => ((h.2 _ s).add (.const p (neg_nonpos.2 ((t.part (s.inf h.1)).dimOf_nonneg .one)))).mono fun n => by dsimp; linarith⟩

namespace IsTightRealisation

theorem lowers (r : 𝓕.IsTightRealisation κ ω P B K) (t : 𝓕.Tempered κ N A) (c : Carries V f N A P B) : 𝓕.Lowers κ ω N A fun n => (f n).preimage (K n) := by
  have m (n) := (c.const n).preimage (r.constant n)
  refine ⟨m, fun S s => ?_⟩
  have := t.dimOf_image_add_le .one r.toTempered c s ⟨(s.inf m).const, fun _ => inf_le_left⟩
    (r.small.mono fun n => by grw [Pi.inf_apply, Lin.Map.image_inf_preimage, (s.image c).le n])
  exact ((r.exc_le (s.image c)).add (.const r.weight (sub_nonpos.2 this))).mono fun n => by rw [excess_image_eq₄]; dsimp; linarith

theorem prod (r : 𝓕.IsTightRealisation κ ω N A M) (r' : 𝓕.IsTightRealisation κ ω P B K) :
    𝓕.IsTightRealisation κ ω (fun n => (N n).prod (P n)) (fun n => (A n).prod (B n)) fun n => (M n).prod (K n) :=
  have t := r.toTempered.prod r'.toTempered
  Lowers.realm (by convert (r.lowers t .fst).inf (r'.lowers t .snd) using 1; ext; simp) t r.weight
    ((r.small.add r'.small).mono (by simp [← Lin.Sub.prod_inf]))

theorem pi {N A M : α → ℕ → Ω.Sub ι} (p : ∀ n, 0 < κ n) (q : ∀ᶠ n in 𝓕.𝒰, 0 < (ω * κ) n) (r : ∀ a, 𝓕.IsTightRealisation κ ω (N a) (A a) (M a)) :
    𝓕.IsTightRealisation κ ω (fun n => .pi (N · n)) (fun n => .pi (A · n)) fun n => .pi (M · n) := by
  have t := Tempered.pi p fun a => (r a).toTempered
  refine Lowers.realm ?_ t q ((Little.sum (s := .univ) (.of_forall p) fun a _ => (r a).small).mono (by simp [← pi_inf]))
  rw [show (fun n => .pi (M · n)) = Finset.univ.inf fun a n => (Lin.Map.ofMat (.pull (a, ·))).preimage (M a n) by ext; simp [Finset.inf_apply]]
  refine Finset.inf_induction (p := (𝓕.Lowers κ ω (fun n => .pi (N · n)) (fun n => .pi (A · n)) ·)) ?_ ?_ ?_
  exacts [⟨fun _ => Class.top _, fun S _ => (Little.const q le_rfl).mono (by simp [exc])⟩, fun _ h _ => h.inf,
    fun a _ => (r a).lowers t ⟨by simp, by simp, by simp⟩]

variable (r : 𝓕.IsTightRealisation κ ω N A M) (s : Inside V S N)
include r s

end IsTightRealisation

theorem Tight.prod (h : 𝓕.Tight κ ω N A M) (k : 𝓕.Tight κ ω P B K) (t : 𝓕.Tempered κ N A) (t' : 𝓕.Tempered κ P B) :
    𝓕.Tight κ ω (fun n => (N n).prod (P n)) (fun n => (A n).prod (B n)) fun n => (M n).prod (K n) :=
  (Little.add h k).mono fun n => by rw [t.dimOf_prod .one t', excess_prod₂]; linarith

theorem Tight.pi {N A M : α → ℕ → Ω.Sub ι} (p : ∀ n, 0 < κ n) (q : ∀ᶠ n in 𝓕.𝒰, 0 < (ω * κ) n) (h : ∀ a, 𝓕.Tight κ ω (N a) (A a) (M a))
    (t : ∀ a, 𝓕.Tempered κ (N a) (A a)) : 𝓕.Tight κ ω (fun n => .pi (N · n)) (fun n => .pi (A · n)) fun n => .pi (M · n) :=
  have e := tendsto_nhds_unique (((Tempered.pi p t).tendsto_hullOf .one).congr fun Λ => Sized.hullOf_pi .one Λ.cast_nonneg p fun a => (t a).1)
    (tendsto_finsetSum _ fun a _ => (t a).tendsto_hullOf .one)
  (Little.sum (s := .univ) q fun a _ => h a).mono (by simp [e, Finset.sum_mul])

end Family

end SteinbergRankThree.Hodge
