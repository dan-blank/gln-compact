import GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.Towers

namespace FormsAsCovers.Cover.Model
open Grand Grand.Variety GaussianFoundations.Laurent Filter FormsAsCovers.Tests Sec FormsAsCovers.Graph Grand.Limit Finset
open Tower hiding X
open Stage hiding X
noncomputable section
variable {K Λ E P : Type} [OpField K] [_root_.Ring Λ] [AddCommGroup E] [Module ℚ E] {d : ℕ}

instance instIsDirectedOrderForall {ι α : Type*} [Preorder α] [IsDirectedOrder α] : IsDirectedOrder (ι → α) := ⟨fun a b => by choose c p q using fun i => exists_ge_ge (a i) (b i); exact ⟨c, p, q⟩⟩

theorem exists_above {α ι : Type*} [Preorder α] [IsDirectedOrder α] [Nonempty α] [Countable ι] (f : ι → ℕ → α) : ∃ X : ℕ → α, ∀ i, ∀ᶠ n in late, f i n ≤ X n := by
  obtain ⟨e, inj⟩ := Countable.exists_injective_nat ι
  choose X le using fun n => (((Set.finite_Iic n).preimage inj.injOn).image (f · n)).bddAbove
  exact ⟨X, fun i => Nat.hyperfilter_le_atTop ((eventually_ge_atTop (e i)).mono fun n l => le n ⟨i, l, rfl⟩)⟩

section
variable {Y : Numbers E d}

variable (K Λ Y) in
structure Piece where
  V : Submodule ℚ E
  X : Variety K V d
  numbers : X.numbers = Y.comap V.subtype.toAddMonoidHom
  iso : Λ ≃+* X.Lim

def Piece.Maps (γ : Λ → Λ) (f : E → E) (A B : Piece K Λ Y) : Prop := ∃ j : Inclusion A.X B.X, (∀ s, j.ring (A.iso s) = B.iso (γ s)) ∧ ∀ φ, (j.exp φ).1 = f φ

theorem Piece.Maps.trans {γ e} {A B C : Piece K Λ Y} : Piece.Maps γ e A B → Piece.Maps id id B C → Piece.Maps γ e A C
  | ⟨f, a, b⟩, ⟨g, c, d⟩ => ⟨g.comp f, fun s => (congrArg g.ring (a s)).trans (c _), fun φ => (d _).trans (b φ)⟩

instance : Preorder (Piece K Λ Y) where
  le := Piece.Maps id id
  le_refl _ := ⟨⟨.id _, .id _, fun _ => rfl, fun _ => rfl, id⟩, fun _ => rfl, fun _ => rfl⟩
  le_trans _ _ _ := Piece.Maps.trans

variable (K Λ Y) in
structure Atlas where
  pieces : Set (Piece K Λ Y)
  directed : DirectedOn (· ≤ ·) pieces
  mem (φ) : ∃ A : pieces, φ ∈ A.1.V

instance (𝒜 : Atlas K Λ Y) : IsDirectedOrder 𝒜.pieces := 𝒜.directed.isDirectedOrder
instance (𝒜 : Atlas K Λ Y) : Nonempty 𝒜.pieces := (𝒜.mem 0).nonempty

end

variable [Meets d P] {Y : Numbers E (d + 1)}

variable (P) in
def allConvex : Tests.Space P where
  Convex := { carrier := {D | IsConvex D}, zero_mem' := Divisors.unit_mem (zero_mem _), add_mem' := Divisors.add_mem, smul_mem' c _ := Divisors.smul_mem c.2 }
  sup_mem := Divisors.sup_mem

variable (P Y) in
structure Orders where
  val : P → Val E
  mem_units (u) : u ∈ units P ↔ ∃ φ, (val · φ) = u
  vol {Q} : IsPolytope Q → Y.num (.of Q ^ (d + 1)) = deg (cl (Q ∘ val) ^ (d + 1))
  big : ∃ D : P → ℝ, IsConvex D ∧ 0 < Tests.volume (D ⊔ 0)

variable (o : Orders P Y)

abbrev Piece.stage (A : Piece K Λ Y) : Stage K P where
  E := A.V
  X := A.X
  val p := (o.val p).comp A.V.subtype.toAddMonoidHom
  unit φ := (o.mem_units _).2 ⟨φ, rfl⟩
  vol q := by rw [A.X.vol_eq q, A.numbers, Numbers.comap_num, map_pow, Chow.map_of _ q.toric, o.vol (q.comp _)]; rfl

namespace Atlas
variable (𝒜 : Atlas K Λ Y) {D : P → ℝ} {s : ℕ → Λ}

variable {𝒜} in
abbrev stages (X : ℕ → 𝒜.pieces) (n : ℕ) : Stage K P := (X n).1.stage o

theorem exists_has {t : Set (P → ℝ)} (c : t.Countable) (sub : t ⊆ units P) :
    ∃ X : ℕ → 𝒜.pieces, ∀ X' : ℕ → 𝒜.pieces, (∀ᶠ n in late, X n ≤ X' n) → ∀ u ∈ t, ∀ᶠ n in late, (stages o X' n).Has u := by
  have := c.to_subtype
  choose φ e using fun u : t => (o.mem_units u).1 (sub u.2)
  choose A m using 𝒜.mem
  refine (exists_above fun u _ => A (φ u)).imp fun X a X' b u i => ?_
  filter_upwards [a ⟨u, i⟩, b] with n a b
  obtain ⟨f, -, k⟩ := a.trans b
  exact ⟨f.exp ⟨_, m _⟩, .trans (funext fun p => congrArg (o.val p) (k _)) (e ⟨u, i⟩)⟩

abbrev Seq := {X : ℕ → 𝒜.pieces // ∃ D Q, Stage.Near (stages o X) D Q ∧ 0 < Tests.volume (D ⊔ 0)}

theorem exists_seq (X : ℕ → 𝒜.pieces) : ∃ X' : 𝒜.Seq o, X ≤ X'.1 := by
  obtain ⟨D, c, pos⟩ := o.big
  obtain ⟨t, sub, count, near⟩ := exists_near (K := K) c
  obtain ⟨A, h⟩ := exists_has o 𝒜 count sub
  obtain ⟨B, a, b⟩ := exists_ge_ge A X
  exact ⟨⟨B, D, (near _ (h B (.of_forall a))).imp fun _ q => ⟨q, pos⟩⟩, b⟩

instance : Nonempty (𝒜.Seq o) := (exists_seq o 𝒜 (Classical.arbitrary _)).nonempty

instance : IsDirectedOrder (𝒜.Seq o) := ⟨fun A B => let ⟨X, a, b⟩ := exists_ge_ge A.1 B.1; (exists_seq o 𝒜 X).imp fun _ l => ⟨a.trans l, b.trans l⟩⟩

theorem eventually_has {t : Set (P → ℝ)} (c : t.Countable) (sub : t ⊆ units P) : ∀ᶠ X : 𝒜.Seq o in atTop, ∀ u ∈ t, ∀ᶠ n in late, (stages o X.1 n).Has u :=
  let ⟨A, h⟩ := exists_has o 𝒜 c sub; let ⟨B, l⟩ := exists_seq o 𝒜 A
  (eventually_ge_atTop B).mono fun X k => h X (.of_forall (l.trans k))

theorem eventually_near (c : IsConvex D) : ∀ᶠ X : 𝒜.Seq o in atTop, ∃ Q, Stage.Near (stages o X.1) D Q :=
  let ⟨_, sub, count, near⟩ := exists_near (K := K) c; (eventually_has o 𝒜 count sub).mono fun _ => near _

variable {o 𝒜}

abbrev Seq.tower (X : 𝒜.Seq o) : Tower K (d + 1) P := Stage.tower _ X.2

def Seq.iso (X : 𝒜.Seq o) : (ℕ → Λ) ≃+* X.tower.Ring := .piCongrRight fun n => (X.1 n).1.iso

theorem Seq.mem_sec {X X' : 𝒜.Seq o} {γ : Λ →+* Λ} {f F} (b : Bounded F) (val : ∀ p φ, o.val p (f φ) = o.val (F p) φ)
    (h : ∀ᶠ n in late, Piece.Maps γ f (X.1 n).1 (X'.1 n).1) (m : X.iso s ∈ X.tower.sec D) : X'.iso (γ ∘ s) ∈ X'.tower.sec (D <| F ·) :=
  b.mem_sec (by simp +contextual) (h.mono fun _ ⟨j, a, e⟩ => ⟨j, fun p => AddMonoidHom.ext fun φ => (congrArg (o.val p) (e φ)).trans (val ..), a _⟩) m

theorem Seq.mono {X X' : 𝒜.Seq o} (l : ∀ᶠ n in late, X.1 n ≤ X'.1 n) : X.iso s ∈ X.tower.sec D → X'.iso s ∈ X'.tower.sec D :=
  Seq.mem_sec (γ := .id Λ) (f := id) .id (fun _ _ => rfl) l

variable (o 𝒜) in
def sec (D : P → ℝ) : AddSubgroup (ℕ → Λ) := .ofSub {s | ∀ᶠ X : 𝒜.Seq o in atTop, X.iso s ∈ X.tower.sec D} ⟨0, .of_forall (by simp)⟩ fun s a t b =>
  (Eventually.and a b).mono fun X m => by rw [← sub_eq_add_neg, map_sub]; exact sub_mem m.1 m.2

theorem mem_sec : s ∈ sec o 𝒜 D ↔ ∀ᶠ X : 𝒜.Seq o in atTop, X.iso s ∈ X.tower.sec D := .rfl

theorem Seq.mem (X : 𝒜.Seq o) (m : X.iso s ∈ X.tower.sec D) : s ∈ sec o 𝒜 D := (eventually_ge_atTop X).mono fun _ l => Seq.mono (.of_forall l) m

variable (o 𝒜)

def IsChart (U : P → ℝ) (y : Fin (d + 1 + 1) → Subring.center (ℕ → Λ)) : Prop := ∀ᶠ X : 𝒜.Seq o in atTop,
  ∃ (L : _) (x : ∀ n, _ → Cen (X.tower.X n)), X.tower.Near U L ∧ (∀ n, IsParams _ (L n) (x n)) ∧ ∀ i, X.iso (y i) = (Tower.scalar (x · i)).1

variable [Algebra ℚ K]

end Atlas
end
end FormsAsCovers.Cover.Model
