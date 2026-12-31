import GaussianModel.Arakelov.Digits.ArrowCounts

noncomputable section
namespace Arakelov.Digit
open Finset Filter Topology Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
open scoped Kronecker
variable {k I J : Type} [CommRing k] {d : ℕ} {X : Variety k} {n : I → ℕ+} {U V W Z : I → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [∀ i, Fintype (Z i)]

section
variable {h : X.G} {𝒜 : Atlas X h} {f : ∀ i, Matrix (U i) (V i) X.A} {g : ∀ i, Matrix (V i) (W i) X.A}

theorem Splits.left (s : Splits n 𝒜 g) (inj : ∀ i, 𝒜.ker (g i) = ⊥) (α) : ∃ s : ∀ i, _ →ₗ[𝒜.R α] _, Tidy (n ·) (s ·) ∧ ∀ i v, s i (𝒜.lin α (g i) v) = v :=
  (s α).imp fun _ p => ⟨p.1, fun i v => sub_eq_zero.1 ((congrFun (inj i) α).le ((map_sub (𝒜.lin α (g i)) ..).trans (sub_eq_zero.2 (p.2 i v))))⟩

variable [X.Projective]

theorem Splits.mul (s : Splits n 𝒜 f) (h : ∀ α, ∃ s : ∀ i, _ →ₗ[𝒜.R α] _, Tidy (n ·) (s ·) ∧ ∀ i, ∀ v ∈ 𝒜.range (f i) α,
    s i (𝒜.lin α (g i) v) ∈ 𝒜.range (f i) α ∧ 𝒜.lin α (g i) (s i (𝒜.lin α (g i) v)) = 𝒜.lin α (g i) v) : Splits n 𝒜 fun i => f i * g i := fun α =>
  have ⟨s, a, p⟩ := s α; have ⟨t, b, q⟩ := h α
  ⟨fun i => s i ∘ₗ t i, a.comp b, fun i v => have ⟨⟨_, x⟩, y⟩ := q i _ ⟨v, rfl⟩; by rw [Atlas.lin_mul, Atlas.lin_mul, LinearMap.comp_apply, ← x, p, x, y]⟩

theorem Splits.embed (s : Splits n 𝒜 f) (t : Splits n 𝒜 g) (inj : ∀ i, 𝒜.ker (g i) = ⊥) : Splits n 𝒜 fun i => f i * g i :=
  s.mul fun α => (t.left inj α).imp fun _ p => ⟨p.1, fun i v m => by rw [p.2]; exact ⟨m, rfl⟩⟩

variable {U V W : Type} [Fintype U] [Fintype V] (f : Matrix U V X.A) (g : Matrix V W X.A)

theorem Atlas.range_mul : 𝒜.range (f * g) = fun α => (𝒜.range f α).map (𝒜.lin α g) := by ext; simp [Matrix.map_mul]
end

namespace Setup
variable [e : Standard X] [base : Base X d] {S : Setup d X} [CardHasFewDigits (n ·) U] [CardHasFewDigits (n ·) V] [CardHasFewDigits (n ·) W] [CardHasFewDigits (n ·) Z] {a b c : X.G}

theorem Split.range {f : ∀ i, Matrix (U i) (W i) X.A} {g : ∀ i, Matrix (V i) (W i) X.A} (h : S.Split n a c f) (k : S.Split n b c g) (eq : ∀ i, S.𝒜.range (f i) = S.𝒜.range (g i)) :
    ∀ᶠ w in S.windows, ∀ r p, Path w.l n p → ∀ [Small w.l r (U <| p ·)] [Small w.l r (V <| p ·)] [Small w.l r (W <| p ·)], w.at a c r p f = w.at b c r p g := by
  classical
  obtain ⟨_, _, s, e⟩ := k.next
  filter_upwards [k.exact s e, h.exact s fun i => (eq i).trans (e i)] with w x y r p path _ _ _
  linarith [x r p path, y r p path]

theorem Split.ker {f : ∀ i, Matrix (U i) (V i) X.A} {g : ∀ i, Matrix (U i) (W i) X.A} (h : S.Split n a b f) (k : S.Split n a c g) (eq : ∀ i, S.𝒜.ker (f i) = S.𝒜.ker (g i)) :
    ∀ᶠ w in S.windows, ∀ r p, Path w.l n p → ∀ [Small w.l r (U <| p ·)] [Small w.l r (V <| p ·)] [Small w.l r (W <| p ·)], w.at a b r p f = w.at a c r p g := by
  classical
  obtain ⟨m, o, mo, so, e⟩ := ((h.2.ker h.1).eventually_range (.const 0)).exists
  have s : S.Split n (a - m • S.x.deg) a o := ⟨mo.cast, so⟩
  filter_upwards [s.exact h e, s.exact k fun i => (e i).trans (eq i)] with w x y r p path _ _ _
  linarith [x r p path, y r p path]

variable (n U W) in
structure Presentation (O : I → S.Obj) where
  (a b : X.G)
  f (i) : Matrix (U i) (O i).V X.A
  g (i) : Matrix (O i).V (W i) X.A
  mf : Maps X n (fun i => (O i).a - (n i : ℕ) • a) f
  mg : Maps X n (fun i => (n i : ℕ) • b - (O i).a) g
  sf : Splits n S.𝒜.1 f
  sg : Splits n S.𝒜.1 g
  range (i) : S.𝒜.range (f i) = (O i).K
  ker (i) : S.𝒜.ker (g i) = ⊥
  [slim : CardHasFewDigits (n ·) (O · |>.V)]

variable {K : ∀ i, S.𝒜.Sub (V i)} {t : I → X.G} {O : I → S.Obj}

namespace Presentation
variable {U' W' : I → Type} [∀ i, Fintype (U' i)] [∀ i, Fintype (W' i)] [CardHasFewDigits (n ·) U'] [CardHasFewDigits (n ·) W'] (P : Presentation n U W O) (Q : Presentation n U' W' O)

abbrev value (w : S.Window) (r p) := w.at P.a P.b r p fun i => P.f i * P.g i

theorem split : S.Split n P.a Q.b fun i => P.f i * Q.g i := have := P.slim; ⟨P.mf.mul Q.mg, P.sf.embed Q.sg Q.ker⟩

def comp (φ : J → I) : Presentation (n <| φ ·) (U <| φ ·) (W <| φ ·) (O <| φ ·) :=
  have := P.slim.comp φ
  ⟨P.a, P.b, (P.f <| φ ·), (P.g <| φ ·), ⟨P.mf.1.comp φ, fun _ => P.mf.2 _⟩, ⟨P.mg.1.comp φ, fun _ => P.mg.2 _⟩, fun α => have ⟨_, t, e⟩ := P.sf α; ⟨_, t.family φ, fun _ => e _⟩,
    fun α => have ⟨_, t, e⟩ := P.sg α; ⟨_, t.family φ, fun _ => e _⟩, fun _ => P.range _, fun _ => P.ker _⟩

end Presentation

omit [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] in
theorem Window.congr (w : S.Window) {r} {p q : ℕ+ → I} (f : ∀ i, Matrix (V i) (W i) X.A) (h : p =ᶠ[w.l] q) : w.at a b r p f = w.at a b r q f := by
  have key {p q : ℕ+ → I} (h : ∀ᶠ m in w.l, p m = q m) {y} (has : w.Has a b r p f y) : w.Has a b r q f y :=
    (has.and_eventually (eventually_smallSets_forall.2 h)).mono fun G ⟨⟨mem, A, B, sA, sB, eq⟩, e⟩ =>
      ⟨mem, ⟨A.T, A.good, fun g => (A.equiv g).trans (.cast (congrArg V (e _ g)))⟩, ⟨B.T, B.good, fun g => (B.equiv g).trans (.cast (congrArg W (e _ g)))⟩, sA, sB, by
        have (i j) (e : i = j) (v w) : f j (cast (congrArg V e) v) (cast (congrArg W e) w) = f i v w := by subst e; rfl
        exact .trans (congrArg (w.ν r ⟨a, b, ·⟩) (funext₃ fun m v _ => this _ _ (e m (A.good v)) ..)) eq⟩
  exact congrArg Classical.epsilon (funext fun _ => propext ⟨key h, key h.symm⟩)

variable (S) in
structure Family where
  {I : Type}
  {n : I → ℕ+}
  {U W : I → Type}
  [finU (i) : Fintype (U i)]
  [finW (i) : Fintype (W i)]
  [hasFewDigits_U : CardHasFewDigits (n ·) U]
  [hasFewDigits_W : CardHasFewDigits (n ·) W]
  {O : I → S.Obj}
  P : Presentation n U W O

attribute [instance] Family.finU Family.finW Family.hasFewDigits_U Family.hasFewDigits_W

def Family.Valid (F : S.Family) (l : Ultrafilter ℕ+) (r : ℕ) (p : ℕ+ → F.I) : Prop := Path l F.n p ∧ Small l r (F.U <| p ·) ∧ Small l r (F.W <| p ·)

variable (S) in
structure Joint extends S.Window where
  val : ℕ → (ℕ+ → S.Obj) → ℝ
  germ {r O O'} : (∀ᶠ n in l, O n = O' n) → val r O = val r O'

abbrev Joint.count (w : S.Joint) : S.Count := ⟨w.l, w.is.dvd, w.val, w.germ⟩

variable (S) in
def joint : Filter S.Joint := S.windows.comap (·.1) ⊓ ⨅ F : S.Family, 𝓟 {w | ∀ r p, F.Valid w.l r p → w.val r (F.O <| p ·) = F.P.value w.1 r p}

theorem to_joint {P : S.Window → Prop} (h : ∀ᶠ w in S.windows, P w) : ∀ᶠ w in S.joint, P w.1 := (h.comap _).filter_mono inf_le_left

theorem Presentation.agrees (P : Presentation n U W O) :
    ∀ᶠ w in S.joint, ∀ r p, Path w.l n p → ∀ [Small w.l r (U <| p ·)] [Small w.l r (W <| p ·)], w.val r (O <| p ·) = P.value w.1 r p :=
  mem_inf_of_right (mem_iInf_of_mem ⟨P⟩ fun _ h r p a b c => h r p ⟨a, b, c⟩)

theorem Presentation.add (P : Presentation n U W fun i => (⟨K i, t i⟩ : S.Obj)) (short : ShortDeg (n ·) t) {m : ∀ i, Matrix (V i) (Z i) X.A}
    (mm : Maps X n (fun i => (n i : ℕ) • P.b - t i) m) (sm : Splits n S.𝒜.1 fun i => P.f i * m i) (hK : IsBundle n fun i => K i ⊓ S.𝒜.ker (m i)) :
    ∀ᶠ w in S.joint, ∀ r p, Path w.l n p → ∀ [Small w.l r (U <| p ·)] [Small w.l r (V <| p ·)] [Small w.l r (W <| p ·)] [Small w.l r (Z <| p ·)],
      w.count.at r p K t - w.count.at r p (fun i => K i ⊓ S.𝒜.ker (m i)) t = w.1.at P.a P.b r p fun i => P.f i * m i := by
  classical
  obtain ⟨c, f, mf, sf, range⟩ := (hK.eventually_range short).exists
  let Q : Presentation n _ W fun i => (⟨K i ⊓ S.𝒜.ker (m i), t i⟩ : S.Obj) := ⟨-(c • S.x.deg), P.b, f, P.g, mf.cast, P.mg, sf, P.sg, range, P.ker⟩
  have cols (i α v) : S.𝒜.lin α ((m i).fromCols (P.g i)) v = Sum.elim (S.𝒜.lin α (m i) v) (S.𝒜.lin α (P.g i) v) := by ext (_ | _) <;> rfl
  let R : Presentation n U (fun i => Z i ⊕ W i) fun i => (⟨K i, t i⟩ : S.Obj) := ⟨P.a, P.b, P.f, fun i => (m i).fromCols (P.g i), P.mf,
    ⟨mm.1.fromCols P.mg.1, fun i v => Sum.rec (mm.2 i v) (P.mg.2 i v)⟩, P.sf,
    fun α => have ⟨s, t, e⟩ := P.sg.left P.ker α; ⟨fun i => s i ∘ₗ .funLeft _ _ .inr, t.comp (Tidy.index (V := fun i => Z i ⊕ W i) fun _ => Sum.inr), fun i v => congrArg _ (e i v)⟩, P.range,
    fun i => eq_bot_mono (fun α v (z : _ = _) => funext fun w => congrFun z (.inr w)) (P.ker i)⟩
  obtain ⟨b, G, sG, ker⟩ := (R.split R).next
  have rows (i α v) : S.𝒜.lin α (G i).toRows₂ v = S.𝒜.lin α (G i) (Sum.elim 0 v) := by ext; simp [vecMul, dotProduct]
  have zero (i α v) : S.𝒜.lin α (G i) v = 0 ↔ ∃ u, Sum.elim (S.𝒜.lin α (P.f i * m i) u) (S.𝒜.lin α (P.f i * P.g i) u) = v := by
    simp only [Atlas.lin_mul, ← cols]; simp only [← Atlas.lin_mul]; exact (SetLike.ext_iff.1 (congrFun (ker i) α) v).symm
  have two : S.Split n P.b b (G · |>.toRows₂) := ⟨sG.1.submatrix (fun _ => .inr) fun _ => id, fun α => by
    obtain ⟨s, ts, es⟩ := sG.2 α; obtain ⟨r, tr, er⟩ := sm α
    refine ⟨fun i => (.funLeft _ _ .inr - S.𝒜.lin α (P.f i * P.g i) ∘ₗ r i ∘ₗ .funLeft _ _ .inl) ∘ₗ s i,
      ((Tidy.index fun _ => .inr).sub (((P.split P).1.tidy α).comp (tr.comp (.index fun _ => .inl)))).comp ts, fun i v => ?_⟩
    obtain ⟨u, e⟩ := (zero i α _).1 ((map_sub ..).trans (sub_eq_zero.2 (es i (Sum.elim 0 v))))
    rw [rows, rows, LinearMap.comp_apply]
    refine .trans (.symm (sub_eq_zero.1 ?_)) (es i _)
    generalize s i _ = y at e
    have first : S.𝒜.lin α (P.f i * m i) u = y ∘ .inl := funext fun z => (congrFun e (.inl z)).trans (sub_zero _)
    exact (map_sub ..).symm.trans ((zero ..).2 ⟨r i (y ∘ .inl), funext (Sum.rec (fun z => (congrFun (first ▸ er i u :) z).trans (sub_zero _).symm) fun _ => (sub_sub_cancel ..).symm)⟩)⟩
  filter_upwards [Q.agrees, R.agrees, to_joint ((R.split R).extend sG ker ⟨P.mf.mul mm, sm⟩ two), to_joint ((Q.split Q).exact two fun i => by
    ext α v
    rw [Atlas.range_mul, Q.range]
    simp only [Q, Submodule.mem_comap, rows, Pi.bot_apply, Submodule.mem_bot, zero, Sum.elim_eq_iff, Atlas.lin_mul, ← show _ = K i from P.range i]
    exact ⟨fun ⟨_, ⟨⟨u, e⟩, z⟩, h⟩ => ⟨u, e ▸ ⟨z, h⟩⟩, fun ⟨u, z, h⟩ => ⟨_, ⟨⟨u, rfl⟩, z⟩, h⟩⟩)] with w x y z z' r p path _ _ _ _
  refine .trans (b := w.1.at P.a P.b r p fun i => (R.f i * R.g i).toCols₁) ?_ rfl
  linear_combination y r p path - x r p path + z r p path - z' r p path

theorem Split.count {V W : ℕ+ → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (W n)] [CardHasFewDigits (fun n : ℕ+ => n) V] [CardHasFewDigits (fun n : ℕ+ => n) W] {f : ∀ n, Matrix (V n) (W n) X.A} {r}
    (h : S.Split (fun n => n) a b f) (hV : ∃ C, ∀ n : ℕ+, card (V n) ≤ C * n ^ r) (hW : ∃ C, ∀ n : ℕ+, card (W n) ≤ C * n ^ r) :
    ∀ᶠ w in S.joint, Arrow.Fits ⟨a, b, f⟩ S.x w.T w.c r ∧ w.ν r ⟨a, b, f⟩ = w.val r fun n => ⟨S.𝒜.range (f n), (n : ℕ) • b⟩ := by
  classical
  let P : Presentation (fun n => n) V W fun n => (⟨S.𝒜.range (f n), (n : ℕ) • b⟩ : S.Obj) :=
    ⟨a, b, f, fun _ => 1, h.1.cast, Maps.one.cast, h.2, (Split.one (a := a)).2, fun _ => rfl, fun _ => by ext; simp⟩
  let A (V : ℕ+ → Type) [∀ n, Fintype (V n)] : Copy .univ V := ⟨(.of <| V ·), by simp, fun _ => .refl _⟩
  filter_upwards [P.agrees, to_joint h.fits, to_joint h.value] with w x y z
  refine ⟨y (p := id) (A := A V) (B := A W) (by simp) hV hW, (z (p := id) (A := A V) (B := A W) univ_mem (by simp) hV hW).symm.trans ?_⟩
  simpa [P, Presentation.value] using (@x r id (.of_forall fun _ => rfl) ⟨hV.imp fun _ => .of_forall⟩ ⟨hW.imp fun _ => .of_forall⟩).symm

end Setup
end Arakelov.Digit
