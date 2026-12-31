import GaussianModel.Arakelov.MatrixModules.BundleTensorProduct
import GaussianModel.Arakelov.Digits.AdmissibleForms

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Topology RamanujanBound RamanujanBound.Variety Arakelov.Graded Graded.Mod
open Maass (Scale)
open GaussianFoundations (Site)
open QuaternionForms (Gauge)
open Fintype (card)
open scoped ENNReal
variable {τ : Scale} {k σ K Λ : Type} [CommRing k] [Countable k] [Ring K] {X : Variety k} [X.Projective] {r c : ℕ} {a b e : X.G}

theorem exists_hotel {S T : Set Site} (s : S.Countable) (t : T.Countable) :
    ∃ e : Site ↪ Site, (∀ x, e x ∉ S) ∧ {x | e x ≠ x}.Countable ∧ ∀ x ∈ T \ S, e x = x := by
  classical
  have := s.to_subtype
  obtain ⟨u, i, n⟩ := Site.exists_new (S × ℕ) (s.union t)
  let v : S × ℕ ↪ Site := ⟨fun p => if p.2 = 0 then p.1 else u p, fun p q => by have := n p; have := n q; have := @i p q; grind⟩
  let e := Function.extend v (fun p => v (p.1, p.2 + 1)) id
  have E (x) : (∃ p, v p = x ∧ e x = v (p.1, p.2 + 1)) ∨ x ∉ Set.range v ∧ e x = x :=
    (em _).imp (.imp fun p h => ⟨h, h ▸ v.injective.extend_apply ..⟩) fun h => ⟨h, Function.extend_apply' _ _ _ h⟩
  refine ⟨⟨e, fun x y h => ?_⟩, fun x m => ?_, (Set.countable_range v).mono fun x h => ?_, fun x m => ?_⟩ <;> obtain ⟨p, rfl, a⟩ | a := E x
  · obtain ⟨q, rfl, b⟩ | b := E y <;> simp_all [Prod.ext_iff]
  · obtain ⟨q, rfl, b⟩ | b := E y; exacts [(a.1 ⟨_, b.symm.trans (h.symm.trans a.2)⟩).elim, a.2.symm.trans (h.trans b.2)]
  · exact n (p.1, p.2 + 1) (.inl (Set.mem_of_eq_of_mem a.symm m))
  · exact a.1 ⟨(⟨x, a.2 ▸ m⟩, 0), rfl⟩
  · exact ⟨p, rfl⟩
  · exact (h a.2).elim
  · have := n p; simp only [v, Function.Embedding.coeFn_mk] at m; grind
  · exact a.2

variable (Λ) in
theorem exists_layout [Countable Λ] : ∃ L : Layout Λ, {x | L.spare x ≠ x}.Countable :=
  have l : Λ ↪ Site := Classical.arbitrary _
  have ⟨e, h, c, _⟩ := exists_hotel (Set.countable_range l) Set.countable_empty
  ⟨⟨l, e, fun j s k => h s ⟨j, k⟩⟩, c⟩

instance [Countable Λ] : Inhabited (Layout Λ) := ⟨(exists_layout Λ).choose⟩

variable (τ) in
abbrev _root_.Maass.Scale.unit (i : τ) : ℕ+ := ⟨τ.N i, τ.N_pos i⟩

namespace Digit

variable (τ X) in
abbrev adm : Forms τ X.A X.G := forms X (.ofUnit τ.N .refl)

theorem adm_pow {f} (h : f ∈ X.deg a) : (adm τ X).deg a fun i => f ^ τ.N i := ⟨(Digits.power f .refl).admissible .refl, .of_forall fun _ => X.pow_mem h _⟩

variable (τ) in
abbrev axes (x : X.System (Fin (r + 1))) (cone : AddSubmonoid X.G := ⊤) (h : x.deg ∈ cone := by trivial) : (adm τ X).Axes r := ⟨cone, x.deg, h, _, fun j => adm_pow (x.mem j)⟩

variable {x : X.System σ} {y : (adm τ X).Axes r}

variable (x y) in
structure Among : Prop where
  unit : y.unit = x.deg
  val (j) : ∃ s, ∀ i, y.val j i = x.val s ^ τ.N i

section
variable {U V W : ℕ+ → Type} [∀ n, Fintype (U n)] [∀ n, Fintype (V n)] [∀ n, Fintype (W n)] {f : ∀ n, Matrix (U n) (V n) X.A} {g : ∀ n, Matrix (V n) (W n) X.A}

theorem Matrices.germ (h : Matrices X PNat.val a f) : Entries ((adm τ X).deg a) fun i => f (τ.unit i) := h.entries τ.unit .refl (.of_forall fun _ => rfl)

theorem IsSplit.germ (h : IsSplit x PNat.val c (b - a) f) (o : Among x y) : y.IsSplit c a b fun i => f (τ.unit i) := ⟨h.1.germ, fun j =>
  have ⟨s, e⟩ := o.val j; have ⟨_, m, k⟩ := h.out s; ⟨_, o.unit ▸ m.germ, .of_forall fun i => by rw [k, e, pow_mul']; rfl⟩⟩

theorem IsExact.germ [∀ n, DecidableEq (V n)] (h : IsExact x PNat.val c (b - a) (e - b) f g) (o : Among x y) : y.IsExact c a b e (f <| τ.unit ·) (g <| τ.unit ·) :=
  ⟨h.left.germ, h.right.germ, .of_forall fun _ => h.zero _, fun j =>
    have ⟨s, e⟩ := o.val j; have ⟨_, _, m, n, k⟩ := h.out s; ⟨_, _, o.unit ▸ m.germ, o.unit ▸ n.germ, .of_forall fun i => by rw [k, e, pow_mul']; rfl⟩⟩
end

theorem Arrow.Fits.rows {f : Arrow X} {T n} (h : f.Fits x T c n) : Arakelov.Fits (f.V <| τ.unit ·) n := h.card_le.imp fun _ h => .of_forall fun _ => le_self_add.trans (h _)
theorem Arrow.Fits.cols {f : Arrow X} {T n} (h : f.Fits x T c n) : Arakelov.Fits (f.W <| τ.unit ·) n := h.card_le.imp fun _ h => .of_forall fun _ => le_add_self.trans (h _)

variable (T : (adm τ X).graded.Mod K) (μ : Gauge K)

def count (n : ℕ) (f : Arrow X) : ℝ := (T.rank μ n f.a f.b (f.mat <| τ.unit ·)).toReal

variable {T μ}

end Digit
end Arakelov
